module

public import awesome_exams.ma212.final.y2020_spring.p3_6.statement
import awesome_exams.ma212.sampling
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p3_6

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private lemma sampleMean36_dataA : sampleMean36 5 dataA36 = 15 := by
  unfold sampleMean36 dataA36
  simp only [Fin.sum_univ_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleVariance36_dataA : sampleVariance36 5 dataA36 = 29 / 200 := by
  unfold sampleVariance36 sampleMean36 dataA36
  simp only [Fin.sum_univ_five]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleMean36_dataB : sampleMean36 6 dataB36 = 451 / 30 := by
  unfold sampleMean36 dataB36
  simp only [Fin.sum_univ_six]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma sampleVariance36_dataB : sampleVariance36 6 dataB36 = 17 / 750 := by
  unfold sampleVariance36 sampleMean36 dataB36
  simp only [Fin.sum_univ_six]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]

private lemma fStatObserved36_eq : fStatObserved36 = 435 / 68 := by
  unfold fStatObserved36
  rw [sampleVariance36_dataA, sampleVariance36_dataB]
  norm_num

private lemma sampleVariance36_nonneg {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) :
    0 ≤ sampleVariance36 n x := by
  unfold sampleVariance36 sampleMean36
  have hsum : 0 ≤ ∑ i : Fin n, (x i - (1 / (n : ℝ)) * ∑ j : Fin n, x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnR : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  exact mul_nonneg (by positivity) hsum

private lemma measurable_fPivotRatio36 (σ1sq σ2sq : ℝ) :
    Measurable (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
      fPivotRatio36 σ1sq σ2sq p) := by
  unfold fPivotRatio36 sampleVariance36 sampleMean36
  fun_prop

private lemma rejectPrecisionNull36_of_approx {q_F : ℝ}
    (happrox : |q_F - 519 / 100| ≤ 1 / 100) :
    rejectPrecisionNull36 q_F fStatObserved36 := by
  unfold rejectPrecisionNull36
  rw [fStatObserved36_eq]
  have hle : q_F ≤ 520 / 100 := by
    have := abs_le.mp happrox
    linarith [this.2]
  have hlt : (520 / 100 : ℝ) < 435 / 68 := by norm_num
  linarith

/-! ### Unconditional $F(4,5)$ pivot law, CDF, probability normalization, and quantile bounds -/

private lemma fPivot_hasLaw36 {μ1 μ2 σ1sq σ2sq : ℝ} (hσ1 : 0 < σ1sq) (hσ2 : 0 < σ2sq) :
    (twoSample36 μ1 μ2 σ1sq σ2sq).map (fPivotRatio36 σ1sq σ2sq) = fMeasure36 4 5 := by
  have hv1 : 0 < Real.toNNReal σ1sq := Real.toNNReal_pos.mpr hσ1
  have hv2 : 0 < Real.toNNReal σ2sq := Real.toNNReal_pos.mpr hσ2
  have hlaw := awesome_exams.ma212.sampling.fPivot_hasLaw_f 4 5 (by norm_num) (by norm_num)
    μ1 μ2 (Real.toNNReal σ1sq) (Real.toNNReal σ2sq) hv1 hv2
  have hfn : fPivotRatio36 σ1sq σ2sq = fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
      (sampling.sampleVar 5 p.1 / ((Real.toNNReal σ1sq : NNReal) : ℝ)) /
        (sampling.sampleVar 6 p.2 / ((Real.toNNReal σ2sq : NNReal) : ℝ)) := by
    ext p
    have hm1 : sampleMean36 5 p.1 = sampling.sampleMean 5 p.1 := by
      unfold sampleMean36 sampling.sampleMean; ring
    have hv1' : sampleVariance36 5 p.1 = sampling.sampleVar 5 p.1 := by
      unfold sampleVariance36 sampling.sampleVar; rw [hm1]; ring
    have hm2 : sampleMean36 6 p.2 = sampling.sampleMean 6 p.2 := by
      unfold sampleMean36 sampling.sampleMean; ring
    have hv2' : sampleVariance36 6 p.2 = sampling.sampleVar 6 p.2 := by
      unfold sampleVariance36 sampling.sampleVar; rw [hm2]; ring
    unfold fPivotRatio36
    rw [hv1', hv2', Real.coe_toNNReal σ1sq hσ1.le, Real.coe_toNNReal σ2sq hσ2.le]
  have hfm : sampling.fMeasure (4 : ℝ) (5 : ℝ) = fMeasure36 4 5 := by
    unfold sampling.fMeasure fMeasure36 sampling.fPDF fDensity36
    congr 1; ext x
    by_cases hx : 0 < x
    · rw [ite_eq_left ⟨by norm_num, by norm_num, hx⟩, ite_eq_left hx]
      congr 1; push_cast; ring_nf
    · rw [ite_eq_right (fun h => hx h.2.2), ite_eq_right hx]
  rw [twoSample36, normalSample36, normalSample36, hfn, ← hfm]
  simpa only [Nat.cast_ofNat, show (4 : ℕ) + 1 = 5 by rfl, show (5 : ℕ) + 1 = 6 by rfl] using hlaw

private lemma fDensity36_45_eq_of_pos {x : ℝ} (hx : 0 < x) :
    fDensity36 4 5 x = (28 / 5 : ℝ) * x * Real.rpow (1 + (4 / 5 : ℝ) * x) (-(9 / 2 : ℝ)) := by
  unfold fDensity36
  rw [ite_eq_left hx]
  have hg9 : Real.Gamma (9 / 2 : ℝ) = (35 / 4 : ℝ) * Real.Gamma (5 / 2 : ℝ) := by
    have h1 : Real.Gamma (9 / 2 : ℝ) = (7 / 2 : ℝ) * Real.Gamma (7 / 2 : ℝ) := by
      simpa [show (7 / 2 : ℝ) + 1 = 9 / 2 by norm_num] using
        Real.Gamma_add_one (show (7 / 2 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.Gamma (7 / 2 : ℝ) = (5 / 2 : ℝ) * Real.Gamma (5 / 2 : ℝ) := by
      simpa [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] using
        Real.Gamma_add_one (show (5 / 2 : ℝ) ≠ 0 by norm_num)
    rw [h1, h2]; ring
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    simp
  have hg5 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  push_cast
  rw [show (4 + 5 : ℝ) / 2 = 9 / 2 by norm_num,
    show (4 : ℝ) / 2 = 2 by norm_num,
    show (5 : ℝ) / 2 = 5 / 2 by norm_num,
    hg9, hg2,
    show Real.rpow ((4 : ℝ) / 5) 2 = 16 / 25 by
      change ((4 : ℝ) / 5) ^ (2 : ℝ) = 16 / 25
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
    show Real.rpow x (2 - 1) = x by
      change x ^ ((2 : ℝ) - 1) = x; norm_num,
    show -(9 / 2 : ℝ) = -(9 / 2) by rfl]
  field_simp [hg5]
  ring

private noncomputable def F45 (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - Real.rpow (1 + (4 / 5 : ℝ) * x) (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * x)
  else 0

private lemma F45_hasDerivAt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt F45 (fDensity36 4 5 x) x := by
  have hbpos : 0 < 1 + (4 / 5 : ℝ) * x := by positivity
  let G : ℝ → ℝ := fun t =>
    1 - Real.rpow (1 + (4 / 5 : ℝ) * t) (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * t)
  have hG : HasDerivAt G (fDensity36 4 5 x) x := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + (4 / 5 : ℝ) * t) (4 / 5 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 / 5 : ℝ)).const_add 1
    have hpow : HasDerivAt (fun t : ℝ => Real.rpow (1 + (4 / 5 : ℝ) * t) (-(7 / 2 : ℝ)))
        (-(7 / 2 : ℝ) * Real.rpow (1 + (4 / 5 : ℝ) * x) (-(7 / 2 : ℝ) - 1) * (4 / 5 : ℝ)) x := by
      have h := h1.rpow_const (p := -(7 / 2 : ℝ)) (Or.inl hbpos.ne')
      convert h using 1
      change -(7 / 2 : ℝ) * (1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ) - 1) * (4 / 5 : ℝ) =
        (4 / 5 : ℝ) * (-(7 / 2 : ℝ)) * (1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ) - 1)
      ring
    have hlin : HasDerivAt (fun t : ℝ => 1 + (14 / 5 : ℝ) * t) (14 / 5 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (14 / 5 : ℝ)).const_add 1
    have hprod := (hpow.mul hlin).const_sub 1
    convert hprod using 1
    rw [fDensity36_45_eq_of_pos hx]
    have hrel : Real.rpow (1 + (4 / 5 : ℝ) * x) (-(7 / 2 : ℝ)) =
        (1 + (4 / 5 : ℝ) * x) * Real.rpow (1 + (4 / 5 : ℝ) * x) (-(9 / 2 : ℝ)) := by
      change (1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ)) =
        (1 + (4 / 5 : ℝ) * x) * (1 + (4 / 5 : ℝ) * x) ^ (-(9 / 2 : ℝ))
      calc (1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ))
          = (1 + (4 / 5 : ℝ) * x) ^ ((1 : ℝ) + -(9 / 2 : ℝ)) := by congr 1; norm_num
        _ = (1 + (4 / 5 : ℝ) * x) ^ (1 : ℝ) * (1 + (4 / 5 : ℝ) * x) ^ (-(9 / 2 : ℝ)) :=
            Real.rpow_add hbpos _ _
        _ = (1 + (4 / 5 : ℝ) * x) * (1 + (4 / 5 : ℝ) * x) ^ (-(9 / 2 : ℝ)) := by
            rw [Real.rpow_one]
    rw [show -(7 / 2 : ℝ) - 1 = -(9 / 2 : ℝ) by norm_num, hrel]
    ring
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  dsimp [F45, G]
  exact ite_eq_left ht.le

private lemma F45_tendsto_top : Tendsto F45 atTop (𝓝 1) := by
  have hbase : Tendsto (fun x : ℝ => 1 + (4 / 5 : ℝ) * x) atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (by norm_num))
  have hrpow : Tendsto (fun x : ℝ => (1 + (4 / 5 : ℝ) * x) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp hbase
  have hbound : Tendsto (fun x : ℝ =>
      Real.rpow (1 + (4 / 5 : ℝ) * x) (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * x)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hrpow.const_mul (7 / 2 : ℝ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hbpos : 0 < 1 + (4 / 5 : ℝ) * x := by positivity
      have hlin : 1 + (14 / 5 : ℝ) * x ≤ (7 / 2 : ℝ) * (1 + (4 / 5 : ℝ) * x) := by linarith
      calc Real.rpow (1 + (4 / 5 : ℝ) * x) (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * x)
          ≤ (1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ)) * ((7 / 2 : ℝ) * (1 + (4 / 5 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left hlin (Real.rpow_nonneg hbpos.le _)
        _ = (7 / 2 : ℝ) * ((1 + (4 / 5 : ℝ) * x) ^ (-(7 / 2 : ℝ)) *
              (1 + (4 / 5 : ℝ) * x) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (7 / 2 : ℝ) * (1 + (4 / 5 : ℝ) * x) ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hbpos]; congr 2; norm_num
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hbound
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp [F45, hx]

private lemma fMeasure36_real_Iic (x : ℝ) :
    (fMeasure36 4 5).real (Set.Iic x) = F45 x := by
  have hnn : ∀ t : ℝ, 0 ≤ fDensity36 4 5 t := fun t => by
    by_cases ht : 0 < t
    · rw [fDensity36_45_eq_of_pos ht]
      have hb : 0 ≤ 1 + (4 / 5 : ℝ) * t := by linarith
      exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (Real.rpow_nonneg hb _)
    · unfold fDensity36; simp [ht]
  have hcont_f_on : ∀ a b : ℝ, 0 ≤ a → ContinuousOn (fDensity36 4 5) (Set.Icc a b) := by
    intro a b ha
    let g : ℝ → ℝ := fun t => (28 / 5 : ℝ) * t * (1 + (4 / 5 : ℝ) * t) ^ (-(9 / 2 : ℝ))
    have hg : ContinuousOn g (Set.Icc a b) := by
      refine ((continuousOn_const.mul continuousOn_id).mul
        (ContinuousOn.rpow_const (by fun_prop) fun t ht => ?_))
      exact Or.inl (by linarith [ha, ht.1] : 1 + (4 / 5 : ℝ) * t ≠ 0)
    refine hg.congr fun t ht => ?_
    by_cases ht0 : 0 < t
    · exact fDensity36_45_eq_of_pos ht0
    · have : t = 0 := le_antisymm (not_lt.mp ht0) (ha.trans ht.1)
      subst this; unfold fDensity36; simp [g]
  have hint_pos : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ t in a..b, fDensity36 4 5 t = F45 b - F45 a := by
    intro a b ha hab
    have hcont : ContinuousOn F45 (Set.Icc a b) := by
      have : Set.EqOn F45 (fun t =>
          1 - (1 + (4 / 5 : ℝ) * t) ^ (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * t)) (Set.Icc a b) :=
        fun t ht => ite_eq_left (ha.trans ht.1)
      refine (ContinuousOn.sub continuousOn_const
        ((ContinuousOn.rpow_const (by fun_prop)
          (fun t ht => Or.inl (by linarith [ha, ht.1] : 1 + (4 / 5 : ℝ) * t ≠ 0))).mul
          (by fun_prop))).congr this
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F45 (fDensity36 4 5 t) t :=
      fun t ht => F45_hasDerivAt_pos (lt_of_le_of_lt ha ht.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
      ((hcont_f_on a b ha).intervalIntegrable_of_Icc hab)
  rw [Measure.real, fMeasure36, withDensity_apply _ measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · have hsplit : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht => (le_or_gt t 0).elim Or.inl (fun h => Or.inr ⟨h, ht⟩),
        fun h => h.elim (fun h => h.trans hx) And.right⟩
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    have hz : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (fDensity36 4 5 t) = 0 := by
      have : ∀ t ∈ Set.Iic (0 : ℝ), ENNReal.ofReal (fDensity36 4 5 t) = 0 := fun t ht => by
        unfold fDensity36; simp [not_lt.mpr ht]
      rw [setLIntegral_congr_fun measurableSet_Iic this, lintegral_zero]
    rw [hz, zero_add]
    have hint_oc : IntegrableOn (fDensity36 4 5) (Set.Ioc 0 x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
        ((hcont_f_on 0 x le_rfl).intervalIntegrable_of_Icc hx)
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] fDensity36 4 5 := ae_of_all _ hnn
    have hF0 : F45 0 = 0 := by unfold F45; norm_num
    have hFx_nn : 0 ≤ F45 x := by
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, fDensity36 4 5 t :=
        intervalIntegral.integral_nonneg hx fun t _ => hnn t
      rw [hint_pos 0 x le_rfl hx, hF0, sub_zero] at hnonneg
      exact hnonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint_oc hnn_ae,
      ← intervalIntegral.integral_of_le hx, hint_pos 0 x le_rfl hx, hF0, sub_zero,
      ENNReal.toReal_ofReal hFx_nn]
  · have hz : ∫⁻ t in Set.Iic x, ENNReal.ofReal (fDensity36 4 5 t) = 0 := by
      have : ∀ t ∈ Set.Iic x, ENNReal.ofReal (fDensity36 4 5 t) = 0 := fun t ht => by
        unfold fDensity36; simp [not_lt.mpr (ht.trans (le_of_not_ge hx))]
      rw [setLIntegral_congr_fun measurableSet_Iic this, lintegral_zero]
    rw [hz, ENNReal.toReal_zero, F45, ite_eq_right hx]

private lemma F45_strictMonoOn : StrictMonoOn F45 (Set.Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · have : Set.EqOn F45 (fun t =>
        1 - (1 + (4 / 5 : ℝ) * t) ^ (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * t)) (Set.Ici 0) :=
      fun t ht => ite_eq_left ht
    exact (ContinuousOn.sub continuousOn_const
      ((ContinuousOn.rpow_const (by fun_prop)
        (fun t (ht : 0 ≤ t) => Or.inl (by linarith : 1 + (4 / 5 : ℝ) * t ≠ 0))).mul
        (by fun_prop))).congr this
  · intro x hx
    have hxpos : 0 < x := by simpa [interior_Ici] using hx
    rw [(F45_hasDerivAt_pos hxpos).deriv, fDensity36_45_eq_of_pos hxpos]
    have hbpos : 0 < 1 + (4 / 5 : ℝ) * x := by linarith
    exact mul_pos (mul_pos (by norm_num) hxpos) (Real.rpow_pos_of_pos hbpos _)

private lemma F45_lt_19_20_at_518 : F45 (518 / 100) < 19 / 20 := by
  unfold F45
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 518 / 100)]
  have hb : (0 : ℝ) < 1 + (4 / 5 : ℝ) * (518 / 100) := by norm_num
  have hsq : (1 + (4 / 5 : ℝ) * (518 / 100)) ^ 7 <
      400 * (1 + (14 / 5 : ℝ) * (518 / 100)) ^ 2 := by norm_num
  have hrpow_sq : (Real.rpow (1 + (4 / 5 : ℝ) * (518 / 100)) (-(7 / 2 : ℝ)) *
      (1 + (14 / 5 : ℝ) * (518 / 100))) ^ 2 =
      (1 + (14 / 5 : ℝ) * (518 / 100)) ^ 2 / (1 + (4 / 5 : ℝ) * (518 / 100)) ^ 7 := by
    rw [mul_pow, show (Real.rpow (1 + (4 / 5 : ℝ) * (518 / 100)) (-(7 / 2 : ℝ))) ^ 2 =
        (1 + (4 / 5 : ℝ) * (518 / 100)) ^ (-7 : ℝ) by
      change ((1 + (4 / 5 : ℝ) * (518 / 100)) ^ (-(7 / 2 : ℝ))) ^ (2 : ℕ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num,
      Real.rpow_neg hb.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hgt : (1 / 20 : ℝ) < Real.rpow (1 + (4 / 5 : ℝ) * (518 / 100)) (-(7 / 2 : ℝ)) *
      (1 + (14 / 5 : ℝ) * (518 / 100)) := by
    have hnn : 0 ≤ Real.rpow (1 + (4 / 5 : ℝ) * (518 / 100)) (-(7 / 2 : ℝ)) *
        (1 + (14 / 5 : ℝ) * (518 / 100)) :=
      mul_nonneg (Real.rpow_nonneg hb.le _) (by norm_num)
    have hsq_gt : ((1 / 20 : ℝ)) ^ 2 <
        (Real.rpow (1 + (4 / 5 : ℝ) * (518 / 100)) (-(7 / 2 : ℝ)) *
          (1 + (14 / 5 : ℝ) * (518 / 100))) ^ 2 := by
      rw [hrpow_sq, lt_div_iff₀ (by positivity)]
      linarith
    nlinarith
  linarith

private lemma F45_gt_19_20_at_520 : (19 / 20 : ℝ) < F45 (520 / 100) := by
  unfold F45
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 520 / 100)]
  have hb : (0 : ℝ) < 1 + (4 / 5 : ℝ) * (520 / 100) := by norm_num
  have hsq : 400 * (1 + (14 / 5 : ℝ) * (520 / 100)) ^ 2 <
      (1 + (4 / 5 : ℝ) * (520 / 100)) ^ 7 := by norm_num
  have hrpow_sq : (Real.rpow (1 + (4 / 5 : ℝ) * (520 / 100)) (-(7 / 2 : ℝ)) *
      (1 + (14 / 5 : ℝ) * (520 / 100))) ^ 2 =
      (1 + (14 / 5 : ℝ) * (520 / 100)) ^ 2 / (1 + (4 / 5 : ℝ) * (520 / 100)) ^ 7 := by
    rw [mul_pow, show (Real.rpow (1 + (4 / 5 : ℝ) * (520 / 100)) (-(7 / 2 : ℝ))) ^ 2 =
        (1 + (4 / 5 : ℝ) * (520 / 100)) ^ (-7 : ℝ) by
      change ((1 + (4 / 5 : ℝ) * (520 / 100)) ^ (-(7 / 2 : ℝ))) ^ (2 : ℕ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num,
      Real.rpow_neg hb.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hlt : Real.rpow (1 + (4 / 5 : ℝ) * (520 / 100)) (-(7 / 2 : ℝ)) *
      (1 + (14 / 5 : ℝ) * (520 / 100)) < (1 / 20 : ℝ) := by
    have hnn : 0 ≤ Real.rpow (1 + (4 / 5 : ℝ) * (520 / 100)) (-(7 / 2 : ℝ)) *
        (1 + (14 / 5 : ℝ) * (520 / 100)) :=
      mul_nonneg (Real.rpow_nonneg hb.le _) (by norm_num)
    have hsq_lt : (Real.rpow (1 + (4 / 5 : ℝ) * (520 / 100)) (-(7 / 2 : ℝ)) *
          (1 + (14 / 5 : ℝ) * (520 / 100))) ^ 2 < ((1 / 20 : ℝ)) ^ 2 := by
      rw [hrpow_sq, div_lt_iff₀ (by positivity)]
      linarith
    nlinarith
  linarith

private lemma isProbabilityMeasure_fMeasure36_45 : IsProbabilityMeasure (fMeasure36 4 5) := by
  have hfm : sampling.fMeasure (4 : ℝ) (5 : ℝ) = fMeasure36 4 5 := by
    unfold sampling.fMeasure fMeasure36 sampling.fPDF fDensity36
    congr 1; ext x
    by_cases hx : 0 < x
    · rw [ite_eq_left ⟨by norm_num, by norm_num, hx⟩, ite_eq_left hx]
      congr 1; push_cast; ring_nf
    · rw [ite_eq_right (fun h => hx h.2.2), ite_eq_right hx]
  rw [← hfm]
  exact sampling.isProbabilityMeasure_fMeasure (by norm_num) (by norm_num)

private lemma exists_f45_quantile95 : ∃ q_F : ℝ, IsQuantile (fMeasure36 4 5) (19 / 20) q_F := by
  have hcont : ContinuousOn F45 (Set.Icc (518 / 100) (520 / 100)) := by
    have : Set.EqOn F45 (fun t =>
        1 - (1 + (4 / 5 : ℝ) * t) ^ (-(7 / 2 : ℝ)) * (1 + (14 / 5 : ℝ) * t))
        (Set.Icc (518 / 100) (520 / 100)) :=
      fun t ht => ite_eq_left (by linarith [ht.1])
    exact (ContinuousOn.sub continuousOn_const
      ((ContinuousOn.rpow_const (by fun_prop)
        (fun t ht => Or.inl (by linarith [ht.1] : 1 + (4 / 5 : ℝ) * t ≠ 0))).mul
        (by fun_prop))).congr this
  obtain ⟨q, hqmem, hqval⟩ := intermediate_value_Icc (by norm_num : (518 / 100 : ℝ) ≤ 520 / 100)
    hcont ⟨F45_lt_19_20_at_518.le, F45_gt_19_20_at_520.le⟩
  refine ⟨q, ?_, ?_⟩
  · rw [fMeasure36_real_Iic, hqval]
  · intro y hy
    rw [fMeasure36_real_Iic] at hy
    by_contra hlt
    have hy_lt_q : y < q := lt_of_not_ge hlt
    by_cases hy0 : 0 ≤ y
    · have := F45_strictMonoOn hy0 (show 0 ≤ q by linarith [hqmem.1]) hy_lt_q
      linarith
    · rw [F45, ite_eq_right hy0] at hy; norm_num at hy

private lemma f45_quantile_approx {q_F : ℝ}
    (hq : IsQuantile (fMeasure36 4 5) (19 / 20) q_F) :
    |q_F - 519 / 100| ≤ 1 / 100 := by
  have hval : F45 q_F = 19 / 20 := by rw [← fMeasure36_real_Iic]; exact hq.1
  have hq0 : 0 ≤ q_F := by
    by_contra hlt
    rw [F45, ite_eq_right hlt] at hval; norm_num at hval
  have hlo : (518 / 100 : ℝ) ≤ q_F := by
    by_contra hlt
    have := F45_strictMonoOn hq0 (by norm_num) (lt_of_not_ge hlt)
    linarith [F45_lt_19_20_at_518]
  have hhi : q_F ≤ 520 / 100 := by
    by_contra hgt
    have := F45_strictMonoOn (by norm_num) hq0 (lt_of_not_ge hgt)
    linarith [F45_gt_19_20_at_520]
  rw [abs_le]; constructor <;> linarith

private lemma rejectPrecisionNull_prob_le {μ1 μ2 σ1sq σ2sq q_F : ℝ}
    (hσ1 : 0 < σ1sq) (hσ2 : 0 < σ2sq)
    (hH0 : H0VarianceRatio36 σ1sq σ2sq)
    (hq : IsQuantile (fMeasure36 4 5) (19 / 20) q_F)
    (happrox : |q_F - 519 / 100| ≤ 1 / 100) :
    (twoSample36 μ1 μ2 σ1sq σ2sq).real
      {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) |
        rejectPrecisionNull36 q_F (sampleVarianceRatio36 p)} ≤ 1 / 20 := by
  have hLaw : (twoSample36 μ1 μ2 σ1sq σ2sq).map (fPivotRatio36 σ1sq σ2sq) = fMeasure36 4 5 :=
    fPivot_hasLaw36 hσ1 hσ2
  let P : Measure ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    twoSample36 μ1 μ2 σ1sq σ2sq
  haveI hP : IsProbabilityMeasure P := by
    dsimp [P, twoSample36, normalSample36]
    infer_instance
  have hprobF : IsProbabilityMeasure (fMeasure36 4 5) := by
    rw [← hLaw]
    infer_instance
  have hqpos : 0 < q_F := by
    have := abs_le.mp happrox
    linarith [this.1]
  let R : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    {p | rejectPrecisionNull36 q_F (sampleVarianceRatio36 p)}
  let S : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    {p | q_F < fPivotRatio36 σ1sq σ2sq p}
  have hsubset : R ⊆ S := by
    intro p hp
    dsimp [R, S] at hp ⊢
    unfold rejectPrecisionNull36 sampleVarianceRatio36 at hp
    by_cases hB : sampleVariance36 6 p.2 = 0
    · rw [hB, div_zero] at hp
      linarith
    · have hBnonneg : 0 ≤ sampleVariance36 6 p.2 :=
        sampleVariance36_nonneg (by norm_num : 1 < 6) p.2
      have hBpos : 0 < sampleVariance36 6 p.2 :=
        lt_of_le_of_ne hBnonneg (Ne.symm hB)
      have hAnonneg : 0 ≤ sampleVariance36 5 p.1 :=
        sampleVariance36_nonneg (by norm_num : 1 < 5) p.1
      have hc : 1 ≤ σ2sq / σ1sq := by
        have hH0' : σ1sq ≤ σ2sq := hH0
        rw [le_div_iff₀ hσ1]
        linarith [hH0']
      have heq : (sampleVariance36 5 p.1 / σ1sq) /
          (sampleVariance36 6 p.2 / σ2sq) =
          (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
            (σ2sq / σ1sq) := by
        field_simp [hσ1.ne', hσ2.ne', hBpos.ne']
      have hr_nonneg : 0 ≤
          sampleVariance36 5 p.1 / sampleVariance36 6 p.2 :=
        div_nonneg hAnonneg hBpos.le
      have hratio_le : sampleVariance36 5 p.1 / sampleVariance36 6 p.2 ≤
          (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
            (σ2sq / σ1sq) := by
        calc
          sampleVariance36 5 p.1 / sampleVariance36 6 p.2 =
              (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) * 1 := by ring
          _ ≤ (sampleVariance36 5 p.1 / sampleVariance36 6 p.2) *
              (σ2sq / σ1sq) := mul_le_mul_of_nonneg_left hc hr_nonneg
      unfold fPivotRatio36
      rw [heq]
      linarith
  have hmono : P.real R ≤ P.real S :=
    measureReal_mono (μ := P) hsubset (measure_ne_top _ _)
  have hSmeasure : P.real S = 1 / 20 := by
    have hmeas : Measurable (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
        fPivotRatio36 σ1sq σ2sq p) :=
      measurable_fPivotRatio36 σ1sq σ2sq
    have hmap : P.real S =
        (P.map (fPivotRatio36 σ1sq σ2sq)).real (Set.Ioi q_F) := by
      rw [map_measureReal_apply hmeas measurableSet_Ioi]
      rfl
    rw [hmap]
    have hLawP : P.map (fPivotRatio36 σ1sq σ2sq) = fMeasure36 4 5 := hLaw
    rw [hLawP]
    haveI := hprobF
    have hcomp : Set.Ioi q_F = (Set.Iic q_F)ᶜ := by ext y; simp
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, hq.1]
    norm_num
  exact hmono.trans (le_of_eq hSmeasure)

theorem p3_6 : p3_6_stmt := by
  refine ⟨sampleVariance36_dataA, sampleVariance36_dataB, fStatObserved36_eq,
    isProbabilityMeasure_fMeasure36_45, exists_f45_quantile95, ?_⟩
  intro q_F hq
  have happrox := f45_quantile_approx hq
  refine ⟨happrox, rejectPrecisionNull36_of_approx happrox, ?_⟩
  intro μ1 μ2 σ1sq σ2sq hσ1 hσ2 hH0
  exact rejectPrecisionNull_prob_le hσ1 hσ2 hH0 hq happrox

end

end awesome_exams.ma212.final.y2020_spring.p3_6
