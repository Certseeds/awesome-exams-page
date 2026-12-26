module

public import awesome_exams.ma117.final.y2022_fall.p4.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Aesop.Main
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p4

open MeasureTheory Metric Set Real

@[expose] public section

private lemma lintegral_Ioc_ofReal {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma integral_poly_12 : (∫ x in (1:ℝ)..2, (2 * x - x ^ 2)) = 2 / 3 := by
  have hderiv : ∀ x ∈ uIcc (1:ℝ) 2,
      HasDerivAt (fun t : ℝ => t ^ 2 - t ^ 3 / 3) (2 * x - x ^ 2) x := by
    intro x _
    convert ((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 1 2)]
  norm_num

private lemma integral_poly_23 : (∫ x in (2:ℝ)..3, (x ^ 2 - 2 * x)) = 4 / 3 := by
  have hderiv : ∀ x ∈ uIcc (2:ℝ) 3,
      HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2) (x ^ 2 - 2 * x) x := by
    intro x _
    convert (((hasDerivAt_pow 3 x).div_const 3).sub (hasDerivAt_pow 2 x)) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 2 3)]
  norm_num


private lemma annulus_volume (r R : ℝ) (hr : 0 ≤ r) (hR : r ≤ R) :
    volume {xz : ℝ × ℝ | r ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
      Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hk : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 * 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
    simp
  have hdist : ∀ xz : ℝ × ℝ,
      dist (WithLp.toLp 2 xz : WithLp 2 (ℝ × ℝ)) 0 = Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := by
    intro xz
    rw [dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hpre : (WithLp.toLp 2 : (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) ⁻¹'
      (closedBall 0 R \ ball 0 r) =
      {xz : ℝ × ℝ | r ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
        Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} := by
    ext xz
    simp only [Set.mem_preimage, Set.mem_sdiff, mem_closedBall, mem_ball, hdist,
      Set.mem_ofPred_eq, not_lt]
    exact and_comm
  have hsub : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r ⊆ closedBall 0 R := by
    intro x hx
    simp only [mem_ball, mem_closedBall] at hx ⊢
    linarith
  have hvol : volume (closedBall (0 : WithLp 2 (ℝ × ℝ)) R \ ball 0 r) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
    have hfin' : volume (Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r) ≠ ⊤ := by
      rw [InnerProductSpace.volume_ball_of_dim_even hk, hk]
      simp [ENNReal.mul_eq_top]
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin',
      InnerProductSpace.volume_closedBall_of_dim_even hk,
      InnerProductSpace.volume_ball_of_dim_even hk, hk]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_two]
    have hc : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
    have hr2 : 0 ≤ r ^ 2 := by positivity
    have hR2 : 0 ≤ R ^ 2 := by positivity
    have hmul : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ 2 * ENNReal.ofReal Real.pi =
        ENNReal.ofReal (Real.pi * a ^ 2) := by
      intro a ha
      rw [← ENNReal.ofReal_pow ha, ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [hmul R (hr.trans hR), hmul r hr, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  rw [← hpre, (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
    ((measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet), hvol]

private lemma hasDerivAt_h1 (t : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (fun u : ℝ => (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u) + u + u ^ 2 / 2)
      (2 * Real.sqrt (1 + t) + 1 + t) t := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hs := h1.sqrt (ne_of_gt ht)
  have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (le_of_lt ht)
  have hsqrt : Real.sqrt (1 + t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hmul := (((h1.mul hs).const_mul (4 / 3 : ℝ))).add
    ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 2))
  convert hmul using 1
  · funext u; simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring
  · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    nlinarith [hsq]

private lemma hasDerivAt_h2 (t : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (fun u : ℝ => 7 * u - u ^ 2 / 2 - (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u))
      (7 - t - 2 * Real.sqrt (1 + t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hs := h1.sqrt (ne_of_gt ht)
  have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (le_of_lt ht)
  have hsqrt : Real.sqrt (1 + t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hmul := ((hasDerivAt_id t).const_mul (7 : ℝ)).sub
    (((hasDerivAt_id t).pow 2).div_const 2) |>.sub ((h1.mul hs).const_mul (4 / 3 : ℝ))
  convert hmul using 1
  · funext u; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring
  · norm_num only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    nlinarith [hsq]

private lemma integral_h1 : (∫ y in (-1 : ℝ)..0, (2 * Real.sqrt (1 + y) + 1 + y)) = 11 / 6 := by
  have hderiv : ∀ y ∈ Ioo (-1 : ℝ) 0,
      HasDerivAt (fun u : ℝ => (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u) + u + u ^ 2 / 2)
        (2 * Real.sqrt (1 + y) + 1 + y) y :=
    fun y hy => hasDerivAt_h1 y (by linarith [hy.1])
  have hcont : ContinuousOn
      (fun u : ℝ => (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u) + u + u ^ 2 / 2)
      (Icc (-1 : ℝ) 0) := by
    fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => 2 * Real.sqrt (1 + y) + 1 + y) volume (-1 : ℝ) 0 :=
    Continuous.intervalIntegrable (by fun_prop) (-1 : ℝ) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 0)
    hcont hderiv hint]
  norm_num [Real.sqrt_eq_zero_of_nonpos]

private lemma integral_h2 : (∫ y in (0 : ℝ)..3, (7 - y - 2 * Real.sqrt (1 + y))) = 43 / 6 := by
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 3,
      HasDerivAt (fun u : ℝ => 7 * u - u ^ 2 / 2 - (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u))
        (7 - y - 2 * Real.sqrt (1 + y)) y :=
    fun y hy => hasDerivAt_h2 y (by linarith [hy.1])
  have hcont : ContinuousOn
      (fun u : ℝ => 7 * u - u ^ 2 / 2 - (4 / 3 : ℝ) * (1 + u) * Real.sqrt (1 + u))
      (Icc (0 : ℝ) 3) := by
    fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => 7 - y - 2 * Real.sqrt (1 + y)) volume (0 : ℝ) 3 :=
    Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 3)
    hcont hderiv hint]
  have h4 : Real.sqrt (1 + (3 : ℝ)) = 2 := by
    rw [show (1 + (3 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [h4]


theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  have hmeas : MeasurableSet region4 := by unfold region4 curve4; measurability
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let f1 : ℝ → ENNReal := (Ioc (1:ℝ) 2).indicator (fun t => ENNReal.ofReal (2 * t - t ^ 2))
  let f2 : ℝ → ENNReal := (Ioc (2:ℝ) 3).indicator (fun t => ENNReal.ofReal (t ^ 2 - 2 * t))
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' region4) = f1 x + f2 x := by
    have hne1 : ∀ᵐ x : ℝ, x ≠ 1 := by rw [ae_iff]; simp
    have hne2 : ∀ᵐ x : ℝ, x ≠ 2 := by rw [ae_iff]; simp
    filter_upwards [hne1, hne2] with x hxne1 hxne2
    by_cases hx12 : x ∈ Ioc (1:ℝ) 2
    · have hx1 : 1 < x := hx12.1
      have hx2 : x ≤ 2 := hx12.2
      have hcx : x ^ 2 - 2 * x ≤ 0 := by nlinarith
      have hset : Prod.mk x ⁻¹' region4 = Icc (x ^ 2 - 2 * x) 0 := by
        ext y
        simp only [Set.mem_preimage, region4, Set.mem_ofPred_eq]
        unfold curve4
        rw [mem_Icc]
        constructor
        · rintro ⟨h1, h3, h | h⟩
          · exact ⟨h.1, h.2⟩
          · constructor <;> linarith [h.1, h.2]
        · rintro ⟨hc, hy0⟩
          exact ⟨hx1.le, by linarith, Or.inl ⟨hc, hy0⟩⟩
      have hx23 : x ∉ Ioc (2:ℝ) 3 := fun h => absurd h.1 (not_lt.mpr hx2)
      rw [hset, Real.volume_Icc]
      simp only [f1, f2, Set.indicator_of_mem hx12, Set.indicator_of_notMem hx23, add_zero]
      congr 1
      ring
    · by_cases hx23 : x ∈ Ioc (2:ℝ) 3
      · have hx2 : 2 < x := hx23.1
        have hx3 : x ≤ 3 := hx23.2
        have hcx : 0 ≤ x ^ 2 - 2 * x := by nlinarith
        have hset : Prod.mk x ⁻¹' region4 = Icc 0 (x ^ 2 - 2 * x) := by
          ext y
          simp only [Set.mem_preimage, region4, Set.mem_ofPred_eq]
          unfold curve4
          rw [mem_Icc]
          constructor
          · rintro ⟨h1, h3, h | h⟩
            · constructor <;> linarith [h.1, h.2]
            · exact h
          · rintro ⟨hy0, hyc⟩
            exact ⟨by linarith, hx3, Or.inr ⟨hy0, hyc⟩⟩
        rw [hset, Real.volume_Icc]
        simp only [f1, f2, Set.indicator_of_mem hx23, Set.indicator_of_notMem hx12,
          zero_add, sub_zero]
      · have hxout : ¬ (1 ≤ x ∧ x ≤ 3) := by
          rintro ⟨h1, h3⟩
          by_cases h2 : x ≤ 2
          · have hlt : 1 < x := by
              rcases lt_or_eq_of_le h1 with h' | h'
              · exact h'
              · exact absurd h'.symm hxne1
            exact hx12 ⟨hlt, h2⟩
          · exact hx23 ⟨by linarith, h3⟩
        have hset : Prod.mk x ⁻¹' region4 = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          unfold region4 curve4
          rintro ⟨h1, h3, _⟩
          exact hxout ⟨h1, h3⟩
        rw [hset, measure_empty]
        simp [f1, f2, hx12, hx23]
  rw [lintegral_congr_ae hsec]
  have hm1 : Measurable f1 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  have hm2 : Measurable f2 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  rw [lintegral_add_left hm1]
  have hI1 : (∫⁻ x, f1 x) = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [show (∫⁻ x, f1 x) = ∫⁻ x in Ioc (1:ℝ) 2, ENNReal.ofReal (2 * x - x ^ 2) from
      lintegral_indicator measurableSet_Ioc _]
    rw [lintegral_Ioc_ofReal (by norm_num : (1:ℝ) ≤ 2)
      (by fun_prop : Continuous (fun x : ℝ => 2 * x - x ^ 2))
      (by intro x hx; nlinarith [hx.1, hx.2]), integral_poly_12]
  have hI2 : (∫⁻ x, f2 x) = ENNReal.ofReal (4 / 3 : ℝ) := by
    rw [show (∫⁻ x, f2 x) = ∫⁻ x in Ioc (2:ℝ) 3, ENNReal.ofReal (x ^ 2 - 2 * x) from
      lintegral_indicator measurableSet_Ioc _]
    rw [lintegral_Ioc_ofReal (by norm_num : (2:ℝ) ≤ 3)
      (by fun_prop : Continuous (fun x : ℝ => x ^ 2 - 2 * x))
      (by intro x hx; nlinarith [hx.1, hx.2]), integral_poly_23]
  rw [hI1, hI2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt
  have hmeas_reg : MeasurableSet region4 := by unfold region4 curve4; measurability
  have hmeas : MeasurableSet (revolveY region4) := by
    unfold revolveY
    exact hmeas_reg.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let f1 : ℝ → ENNReal := (Ioc (-1 : ℝ) 0).indicator
    (fun y => ENNReal.ofReal (Real.pi * (2 * Real.sqrt (1 + y) + 1 + y)))
  let f2 : ℝ → ENNReal := (Ioc (0 : ℝ) 3).indicator
    (fun y => ENNReal.ofReal (Real.pi * (7 - y - 2 * Real.sqrt (1 + y))))
  have hsec : ∀ᵐ y : ℝ, volume (Prod.mk y ⁻¹' (revolveY region4)) = f1 y + f2 y := by
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by rw [ae_iff]; simp,
      show ∀ᵐ y : ℝ, y ≠ -1 by rw [ae_iff]; simp] with y hyne0 hyne_m1
    have hpre_eq : Prod.mk y ⁻¹' (revolveY region4) =
        {xz : ℝ × ℝ | (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2), y) ∈ region4} := rfl
    rw [hpre_eq]
    by_cases hy1 : y ∈ Ioo (-1 : ℝ) 0
    · have hy0 : y < 0 := hy1.2
      have hy1' : 0 ≤ 1 + y := by linarith [hy1.1]
      have hs : 0 ≤ Real.sqrt (1 + y) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt hy1'
      have hset : {xz : ℝ × ℝ | (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2), y) ∈ region4} =
          {xz : ℝ × ℝ | (1 : ℝ) ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
            Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ 1 + Real.sqrt (1 + y)} := by
        ext xz
        simp only [Set.mem_ofPred_eq, region4, curve4]
        have hxz2 : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ^ 2 = xz.1 ^ 2 + xz.2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hxz0 : 0 ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := Real.sqrt_nonneg _
        constructor
        · rintro ⟨h1, h3, h | h⟩
          · have hA : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ 1 + Real.sqrt (1 + y) := by
              nlinarith [h.1]
            exact ⟨h1, hA⟩
          · linarith [h.1]
        · rintro ⟨h1, hR⟩
          have hcurve : (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2)) ^ 2 -
              2 * Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ y := by
            nlinarith
          have hs_le1 : Real.sqrt (1 + y) ≤ 1 := by nlinarith
          have hle3 : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ 3 := by linarith
          exact ⟨h1, hle3, Or.inl ⟨by linarith, hy0.le⟩⟩
      rw [hset, annulus_volume 1 (1 + Real.sqrt (1 + y)) (by norm_num) (by linarith [hs])]
      have hmem1 : y ∈ Ioc (-1:ℝ) 0 := ⟨hy1.1, hy0.le⟩
      have hmem2 : y ∉ Ioc (0:ℝ) 3 := fun h => by linarith [h.1]
      simp only [f1, Set.indicator_of_mem hmem1, f2, Set.indicator_of_notMem hmem2, add_zero]
      congr 1
      congr 1
      nlinarith [hsq]
    · by_cases hy2 : y ∈ Ioc (0 : ℝ) 3
      · have hy0 : 0 < y := hy2.1
        have hy3 : y ≤ 3 := hy2.2
        have hy1' : 0 ≤ 1 + y := by linarith
        have hs : 0 ≤ Real.sqrt (1 + y) := Real.sqrt_nonneg _
        have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt hy1'
        have hsle2 : Real.sqrt (1 + y) ≤ 2 := by nlinarith
        have hset : {xz : ℝ × ℝ | (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2), y) ∈ region4} =
            {xz : ℝ × ℝ | (1 + Real.sqrt (1 + y)) ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ∧
              Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ 3} := by
          ext xz
          simp only [Set.mem_ofPred_eq, region4, curve4]
          have hxz2 : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ^ 2 = xz.1 ^ 2 + xz.2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hxz0 : 0 ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := Real.sqrt_nonneg _
          constructor
          · rintro ⟨h1, h3, h | h⟩
            · linarith [h.2]
            · have : (1 + Real.sqrt (1 + y)) ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := by
                nlinarith [h.2]
              exact ⟨this, h3⟩
          · rintro ⟨hr, h3⟩
            have hcurve : y ≤ (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2)) ^ 2 -
                2 * Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := by
              nlinarith
            exact ⟨by linarith, h3, Or.inr ⟨hy0.le, by linarith⟩⟩
        rw [hset, annulus_volume (1 + Real.sqrt (1 + y)) 3 (by linarith [hs]) (by linarith [hsle2])]
        have hmem1 : y ∉ Ioc (-1:ℝ) 0 := fun h => absurd h.2 (not_le.mpr hy0)
        simp only [f1, f2, Set.indicator_of_mem hy2, Set.indicator_of_notMem hmem1, zero_add]
        congr 1
        congr 1
        nlinarith [hsq]
      · have hyout : y < -1 ∨ 3 < y := by
          by_cases hyl : y ≤ -1
          · rcases lt_or_eq_of_le hyl with hlt | heq
            · exact Or.inl hlt
            · exact absurd heq hyne_m1
          · by_cases hyr : 3 < y
            · exact Or.inr hyr
            · exfalso
              by_cases hle0 : y ≤ 0
              · rcases lt_or_eq_of_le hle0 with hlt | heq0
                · exact hy1 ⟨by linarith, hlt⟩
                · exact absurd heq0 hyne0
              · exact hy2 ⟨by linarith, by linarith⟩
        have hempty : {xz : ℝ × ℝ | (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2), y) ∈ region4} = ∅ := by
          ext xz
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, region4, curve4]
          rintro ⟨h1, h3, h | h⟩
          · have hx0 : 0 ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := Real.sqrt_nonneg _
            have hx2 : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ^ 2 = xz.1 ^ 2 + xz.2 ^ 2 :=
              Real.sq_sqrt (by positivity)
            rcases hyout with hy | hy
            · have hsq_le : (Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) - 1) ^ 2 ≥ 0 := sq_nonneg _
              nlinarith [h.1, h.2]
            · linarith [h.2]
          · rcases hyout with hy | hy
            · linarith [h.1]
            · have hx0 : 0 ≤ Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) := Real.sqrt_nonneg _
              have hx2 : Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ^ 2 = xz.1 ^ 2 + xz.2 ^ 2 :=
                Real.sq_sqrt (by positivity)
              nlinarith [h.2]
        rw [hempty, measure_empty]
        have hmem1 : y ∉ Ioc (-1:ℝ) 0 := fun h => by
          rcases hyout with hl | hr <;> linarith [h.1, h.2]
        have hmem2 : y ∉ Ioc (0:ℝ) 3 := fun h => by
          rcases hyout with hl | hr <;> linarith [h.1, h.2]
        simp only [f1, f2, Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, add_zero]
  rw [lintegral_congr_ae hsec]
  have hm1 : Measurable f1 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  rw [lintegral_add_left hm1]
  have hI1 : (∫⁻ y, f1 y) = ENNReal.ofReal (11 / 6 * Real.pi) := by
    rw [show (∫⁻ y, f1 y) = ∫⁻ y in Ioc (-1:ℝ) 0,
        ENNReal.ofReal (Real.pi * (2 * Real.sqrt (1 + y) + 1 + y)) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun y : ℝ => Real.pi * (2 * Real.sqrt (1 + y) + 1 + y)) := by fun_prop
    have hnn : ∀ y ∈ Icc (-1:ℝ) 0, 0 ≤ Real.pi * (2 * Real.sqrt (1 + y) + 1 + y) := by
      intro y hy
      have hs : 0 ≤ Real.sqrt (1 + y) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith [hy.1])
      apply mul_nonneg Real.pi_nonneg
      nlinarith
    rw [lintegral_Ioc_ofReal (by norm_num : (-1:ℝ) ≤ 0) hf hnn]
    rw [intervalIntegral.integral_const_mul, integral_h1]
    congr 1
    ring
  have hI2 : (∫⁻ y, f2 y) = ENNReal.ofReal (43 / 6 * Real.pi) := by
    rw [show (∫⁻ y, f2 y) = ∫⁻ y in Ioc (0:ℝ) 3,
        ENNReal.ofReal (Real.pi * (7 - y - 2 * Real.sqrt (1 + y))) from
      lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun y : ℝ => Real.pi * (7 - y - 2 * Real.sqrt (1 + y))) := by fun_prop
    have hnn : ∀ y ∈ Icc (0:ℝ) 3, 0 ≤ Real.pi * (7 - y - 2 * Real.sqrt (1 + y)) := by
      intro y hy
      have hs : 0 ≤ Real.sqrt (1 + y) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith [hy.1])
      have hs2 : Real.sqrt (1 + y) ≤ 2 := by nlinarith [hy.2]
      apply mul_nonneg Real.pi_nonneg
      have hprod : 0 ≤ (2 - Real.sqrt (1 + y)) * (4 + Real.sqrt (1 + y)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [lintegral_Ioc_ofReal (by norm_num : (0:ℝ) ≤ 3) hf hnn]
    rw [intervalIntegral.integral_const_mul, integral_h2]
    congr 1
    ring
  rw [hI1, hI2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma117.final.y2022_fall.p4
