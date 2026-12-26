module

public import awesome_exams.ma102a.midterm.y2024_spring.p5.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p5

open MeasureTheory Metric Set

public section

private lemma lintegral_Ioc_ofReal' {a b : ℝ} (h : a ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le h]
  have hint : IntegrableOn f (Ioc a b) volume :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hnn x ⟨hx.1.le, hx.2⟩
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn').symm

private lemma disk_volume (R : ℝ) (hR : 0 ≤ R) :
    volume {xz : ℝ × ℝ | Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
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
      (closedBall 0 R) = {xz : ℝ × ℝ | Real.sqrt (xz.1 ^ 2 + xz.2 ^ 2) ≤ R} := by
    ext xz
    simp only [Set.mem_preimage, mem_closedBall, hdist, Set.mem_ofPred_eq]
  have hvol : volume (closedBall (0 : WithLp 2 (ℝ × ℝ)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [InnerProductSpace.volume_closedBall_of_dim_even hk, hk]
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_pow hR, ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [← hpre, (WithLp.volume_preserving_toLp ℝ ℝ).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, hvol]

private lemma vol_integral (a b : ℝ) (ha : 0 < a) :
    (∫ x in a..(2 * a), Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2)) =
      4 * Real.pi * a * b ^ 2 / 3 := by
  have hderiv : ∀ x ∈ uIcc a (2 * a),
      HasDerivAt (fun u : ℝ => Real.pi * (b / a) ^ 2 * (u ^ 3 / 3 - a ^ 2 * u))
        (Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2)) x := by
    intro x _
    have hsub : HasDerivAt (fun u : ℝ => u ^ 3 / 3 - a ^ 2 * u) (x ^ 2 - a ^ 2) x := by
      have hp := (hasDerivAt_pow 3 x).div_const 3
      have hl := (hasDerivAt_id' x).const_mul (a ^ 2)
      convert hp.sub hl using 1
      norm_num
    exact hsub.const_mul (Real.pi * (b / a) ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a (2 * a))]
  field_simp [ne_of_gt ha]
  ring

theorem p5_1 : p5_1_stmt := by
  intro a b ha hb
  have hmeas_reg : MeasurableSet (region5 a b) := by
    unfold region5 f
    measurability
  have hmeas : MeasurableSet (revolveX (region5 a b)) := by
    unfold revolveX
    exact hmeas_reg.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let F : ℝ → ENNReal := (Ioc a (2 * a)).indicator
    (fun x => ENNReal.ofReal (Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2)))
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' revolveX (region5 a b)) = F x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ a by rw [ae_iff]; simp,
      show ∀ᵐ x : ℝ, x ≠ 2 * a by rw [ae_iff]; simp] with x hxnea hxne2a
    have hpre_eq : Prod.mk x ⁻¹' revolveX (region5 a b) =
        {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region5 a b} := rfl
    rw [hpre_eq]
    by_cases hx : x ∈ Ioo a (2 * a)
    · have hxa : a < x := hx.1
      have hx2a : x < 2 * a := hx.2
      have hxx : 0 ≤ x ^ 2 - a ^ 2 := by nlinarith
      have hf0 : 0 ≤ f a b x := by
        unfold f
        positivity
      have hf2 : (f a b x) ^ 2 = (b / a) ^ 2 * (x ^ 2 - a ^ 2) := by
        unfold f
        rw [mul_pow, Real.sq_sqrt hxx]
      have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region5 a b} =
          {yz : ℝ × ℝ | Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ f a b x} := by
        ext yz
        simp only [Set.mem_ofPred_eq, region5]
        have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
        constructor
        · rintro ⟨_, _, _, h4⟩
          exact h4
        · intro hR
          exact ⟨hxa.le, hx2a.le, hr0, hR⟩
      rw [hset, disk_volume _ hf0]
      have hval : Real.pi * (f a b x) ^ 2 =
          Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2) := by
        rw [hf2]
        ring
      rw [hval]
      have hmem : x ∈ Ioc a (2 * a) := ⟨hxa, hx2a.le⟩
      simp only [F, Set.indicator_of_mem hmem]
    · have hxout : x < a ∨ 2 * a < x := by
        rcases lt_or_gt_of_ne hxnea with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hxne2a with h2 | h2
          · exact absurd (mem_Ioo.mpr ⟨h, h2⟩) hx
          · exact Or.inr h2
      have hempty : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region5 a b} =
          ∅ := by
        ext yz
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, region5]
        rintro ⟨h1, h2, _, _⟩
        rcases hxout with h | h <;> linarith
      rw [hempty, measure_empty]
      have hmem : x ∉ Ioc a (2 * a) := fun h => by
        rcases hxout with h' | h' <;> linarith [h.1, h.2]
      simp only [F, Set.indicator_of_notMem hmem]
  rw [lintegral_congr_ae hsec]
  rw [show (∫⁻ x, F x) = ∫⁻ x in Ioc a (2 * a),
      ENNReal.ofReal (Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2)) from
    lintegral_indicator measurableSet_Ioc _]
  have hf : Continuous (fun x : ℝ => Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2)) := by
    fun_prop
  have hnn : ∀ x ∈ Icc a (2 * a), 0 ≤ Real.pi * (b / a) ^ 2 * (x ^ 2 - a ^ 2) := by
    intro x hx
    have hxa : a ≤ x := hx.1
    exact mul_nonneg (by positivity) (by nlinarith)
  rw [lintegral_Ioc_ofReal' (by linarith : a ≤ 2 * a) hf hnn, vol_integral a b ha]

private lemma surf_algebra (s k a b x : ℝ) (hs : s ≠ 0) (hk : k ≠ 0)
    (hu : k * x + s ≠ 0) (hk_sq : k ^ 2 = a ^ 2 + b ^ 2)
    (hsq : s ^ 2 = (a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) :
    (1 / 2) * s + (x / 2) * (2 * (a ^ 2 + b ^ 2) * x / (2 * s)) -
      (a ^ 4 / (2 * k)) * ((k + 2 * (a ^ 2 + b ^ 2) * x / (2 * s)) / (k * x + s)) =
      s := by
  have h1 : (k + 2 * (a ^ 2 + b ^ 2) * x / (2 * s)) / (k * x + s) = k / s := by
    field_simp
    rw [← hk_sq]
    ring
  rw [h1]
  field_simp
  linarith

private lemma surfPrim_deriv (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo a (2 * a)) :
    HasDerivAt (surfPrim a b)
      (Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4)) x := by
  have hxa : a < x := hx.1
  have hx0 : 0 < x := lt_trans ha hxa
  have hKab : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hk_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hKab
  have hk_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := ne_of_gt hk_pos
  have hxx : 0 < x ^ 2 - a ^ 2 := by nlinarith
  have hQpos : 0 < (a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4 := by
    nlinarith [mul_pos hKab hxx, sq_nonneg (a * b)]
  have hs_pos : 0 < Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) :=
    Real.sqrt_pos.mpr hQpos
  have hs_ne : Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) ≠ 0 := ne_of_gt hs_pos
  have hs_sq : Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) ^ 2 =
      (a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4 := Real.sq_sqrt hQpos.le
  have hk_sq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hKab.le
  have hu_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) * x +
      Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) := by positivity
  have hQ : HasDerivAt (fun u : ℝ => (a ^ 2 + b ^ 2) * u ^ 2 - a ^ 4)
      (2 * (a ^ 2 + b ^ 2) * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (a ^ 2 + b ^ 2)).sub_const (a ^ 4) using 1
    ring
  have hs := hQ.sqrt (ne_of_gt hQpos)
  have hT1 := ((hasDerivAt_id' x).div_const 2).mul hs
  have harg := ((hasDerivAt_id' x).const_mul (Real.sqrt (a ^ 2 + b ^ 2))).add hs
  have hT2 := (harg.log (ne_of_gt hu_pos)).const_mul
    (a ^ 4 / (2 * Real.sqrt (a ^ 2 + b ^ 2)))
  have hsub := hT1.sub hT2
  have halg := surf_algebra (Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4))
    (Real.sqrt (a ^ 2 + b ^ 2)) a b x hs_ne hk_ne (ne_of_gt hu_pos) hk_sq hs_sq
  unfold surfPrim
  refine hsub.congr_deriv ?_
  refine Eq.trans ?_ halg
  simp only [Pi.add_apply]
  ring

private lemma surfPrim_continuousOn (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) :
    ContinuousOn (surfPrim a b) (Icc a (2 * a)) := by
  have hKab : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hk_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hKab
  have hscont : ContinuousOn
      (fun u : ℝ => Real.sqrt ((a ^ 2 + b ^ 2) * u ^ 2 - a ^ 4)) (Icc a (2 * a)) := by
    apply ContinuousOn.sqrt
    fun_prop
  have hu_ne : ∀ u ∈ Icc a (2 * a),
      Real.sqrt (a ^ 2 + b ^ 2) * u +
        Real.sqrt ((a ^ 2 + b ^ 2) * u ^ 2 - a ^ 4) ≠ 0 := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    have hku : 0 < Real.sqrt (a ^ 2 + b ^ 2) * u := mul_pos hk_pos hu0
    exact ne_of_gt (add_pos_of_pos_of_nonneg hku (Real.sqrt_nonneg _))
  have hlin : ContinuousOn
      (fun u : ℝ => Real.sqrt (a ^ 2 + b ^ 2) * u +
        Real.sqrt ((a ^ 2 + b ^ 2) * u ^ 2 - a ^ 4)) (Icc a (2 * a)) :=
    (continuousOn_const.mul continuousOn_id).add hscont
  have hlog := hlin.log hu_ne
  unfold surfPrim
  exact ((continuousOn_id.div_const 2).mul hscont).sub
    (continuousOn_const.mul hlog)

theorem p5_2 : p5_2_stmt := by
  intro a b ha hb
  unfold surfAreaInt
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hab : a ≤ 2 * a := by linarith
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (surfPrim_continuousOn a b ha hb)
    (fun x hx => surfPrim_deriv a b x ha hb hx)
    (Continuous.intervalIntegrable (by fun_prop) a (2 * a))

set_option linter.dupNamespace false in
theorem p5 : p5_stmt := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma102a.midterm.y2024_spring.p5
