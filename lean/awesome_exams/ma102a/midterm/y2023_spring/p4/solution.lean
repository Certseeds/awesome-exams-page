module

public import awesome_exams.ma102a.midterm.y2023_spring.p4.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring.p4

open MeasureTheory Metric Set Real

@[expose] public section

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

private lemma integral_vol_part1 :
    (∫ x in (0 : ℝ)..1, Real.pi * x) = Real.pi / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.pi * (u ^ 2 / 2)) (Real.pi * x) x := by
    intro x _
    convert (((hasDerivAt_pow 2 x).div_const 2).const_mul Real.pi) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

private lemma integral_vol_part2 :
    (∫ x in (1 : ℝ)..2, Real.pi * (2 - x) ^ 2) = Real.pi / 3 := by
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun u : ℝ => Real.pi * (-(2 - u) ^ 3 / 3)) (Real.pi * (2 - x) ^ 2) x := by
    intro x _
    have hsub : HasDerivAt (fun u : ℝ => 2 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 2
    have hp := (hsub.neg.pow 3).div_const 3
    convert (hp.const_mul Real.pi) using 1
    · funext u
      simp only [Pi.neg_apply, Pi.pow_apply]
      ring
    · simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_two]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 1 2)]
  norm_num
  ring

set_option linter.dupNamespace false in
theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt
  have hmeas_reg : MeasurableSet region4 := by unfold region4; measurability
  have hmeas : MeasurableSet omega4 := by
    unfold omega4
    exact hmeas_reg.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  let f1 : ℝ → ENNReal := (Ioc (0 : ℝ) 1).indicator
    (fun x => ENNReal.ofReal (Real.pi * x))
  let f2 : ℝ → ENNReal := (Ioc (1 : ℝ) 2).indicator
    (fun x => ENNReal.ofReal (Real.pi * (2 - x) ^ 2))
  have hsec : ∀ᵐ x : ℝ, volume (Prod.mk x ⁻¹' omega4) = f1 x + f2 x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff]; simp,
      show ∀ᵐ x : ℝ, x ≠ 1 by rw [ae_iff]; simp] with x hxne0 hxne1
    have hpre_eq : Prod.mk x ⁻¹' omega4 =
        {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region4} := rfl
    rw [hpre_eq]
    by_cases hx1 : x ∈ Ioo (0 : ℝ) 1
    · have hx0 : 0 < x := hx1.1
      have hx1' : x < 1 := hx1.2
      have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region4} =
          {yz : ℝ × ℝ | Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ Real.sqrt x} := by
        ext yz
        simp only [Set.mem_ofPred_eq, region4]
        have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
        have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 = yz.1 ^ 2 + yz.2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        constructor
        · rintro ⟨h1, _, _⟩
          nlinarith
        · intro hR
          exact ⟨by nlinarith, by nlinarith, hr0⟩
      rw [hset, disk_volume _ hsx, sq_sqrt hx0.le]
      have hmem1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0, hx1'.le⟩
      have hmem2 : x ∉ Ioc (1 : ℝ) 2 := fun h => by linarith [h.1]
      simp only [f1, f2, Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2,
        add_zero]
    · by_cases hx2 : x ∈ Ioc (1 : ℝ) 2
      · have hx1 : 1 < x := hx2.1
        have hx2' : x ≤ 2 := hx2.2
        have hR0 : 0 ≤ 2 - x := by linarith
        have hset : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region4} =
            {yz : ℝ × ℝ | Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ≤ 2 - x} := by
          ext yz
          simp only [Set.mem_ofPred_eq, region4]
          have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
          have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 = yz.1 ^ 2 + yz.2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          constructor
          · rintro ⟨_, h2, _⟩
            linarith
          · intro hR
            refine ⟨?_, by linarith, hr0⟩
            nlinarith [sq_nonneg (Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) - (2 - x))]
        rw [hset, disk_volume _ hR0]
        have hmem1 : x ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
        simp only [f1, f2, Set.indicator_of_mem hx2, Set.indicator_of_notMem hmem1,
          zero_add]
      · have hxout : x < 0 ∨ 2 < x := by
          by_cases hxl : x ≤ 0
          · rcases lt_or_eq_of_le hxl with hlt | heq
            · exact Or.inl hlt
            · exact absurd heq hxne0
          · by_cases hxr : 2 < x
            · exact Or.inr hxr
            · exfalso
              by_cases hle1 : x ≤ 1
              · rcases lt_or_eq_of_le hle1 with hlt | heq
                · exact hx1 ⟨by linarith, hlt⟩
                · exact absurd heq hxne1
              · exact hx2 ⟨by linarith, by linarith⟩
        have hempty : {yz : ℝ × ℝ | (x, Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2)) ∈ region4} =
            ∅ := by
          ext yz
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, region4]
          rintro ⟨h1, h2, _⟩
          have hr2 : Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) ^ 2 =
              yz.1 ^ 2 + yz.2 ^ 2 := Real.sq_sqrt (by positivity)
          have hr0 : 0 ≤ Real.sqrt (yz.1 ^ 2 + yz.2 ^ 2) := Real.sqrt_nonneg _
          rcases hxout with hx | hx
          · nlinarith [sq_nonneg (yz.1 ^ 2 + yz.2 ^ 2)]
          · linarith
        rw [hempty, measure_empty]
        have hmem1 : x ∉ Ioc (0 : ℝ) 1 := fun h => by
          rcases hxout with hl | hr <;> linarith [h.1, h.2]
        have hmem2 : x ∉ Ioc (1 : ℝ) 2 := fun h => by
          rcases hxout with hl | hr <;> linarith [h.1, h.2]
        simp only [f1, f2, Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2,
          add_zero]
  rw [lintegral_congr_ae hsec]
  have hm1 : Measurable f1 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  have hm2 : Measurable f2 := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  rw [lintegral_add_left hm1]
  have hI1 : (∫⁻ x, f1 x) = ENNReal.ofReal (Real.pi / 2) := by
    rw [show (∫⁻ x, f1 x) = ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (Real.pi * x) from lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => Real.pi * x) := by fun_prop
    have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.pi * x := by
      intro x hx
      exact mul_nonneg Real.pi_nonneg hx.1
    rw [lintegral_Ioc_ofReal' (by norm_num : (0 : ℝ) ≤ 1) hf hnn, integral_vol_part1]
  have hI2 : (∫⁻ x, f2 x) = ENNReal.ofReal (Real.pi / 3) := by
    rw [show (∫⁻ x, f2 x) = ∫⁻ x in Ioc (1 : ℝ) 2,
        ENNReal.ofReal (Real.pi * (2 - x) ^ 2) from lintegral_indicator measurableSet_Ioc _]
    have hf : Continuous (fun x : ℝ => Real.pi * (2 - x) ^ 2) := by fun_prop
    have hnn : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ Real.pi * (2 - x) ^ 2 := by
      intro x hx
      exact mul_nonneg Real.pi_nonneg (sq_nonneg _)
    rw [lintegral_Ioc_ofReal' (by norm_num : (1 : ℝ) ≤ 2) hf hnn, integral_vol_part2]
  rw [hI1, hI2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma surf1_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.pi / 6) * (Real.sqrt (4 * u ^ 2 + 1)) ^ 3)
      ((2 * Real.pi) * (t * Real.sqrt (4 * t ^ 2 + 1))) t := by
  have hpos : (0 : ℝ) < 4 * t ^ 2 + 1 := by positivity
  have hne : Real.sqrt (4 * t ^ 2 + 1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hinner : HasDerivAt (fun u : ℝ => 4 * u ^ 2 + 1) (8 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul 4).add_const 1 using 1
    norm_num
    ring
  have hsq := hinner.sqrt (ne_of_gt hpos)
  have hpow := (hsq.pow 3).const_mul (Real.pi / 6)
  convert hpow using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_two]
  have hs : Real.sqrt (4 * t ^ 2 + 1) ^ 2 = 4 * t ^ 2 + 1 := Real.sq_sqrt hpos.le
  field_simp [hne]
  norm_num
  ring

set_option linter.dupNamespace false in
theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt surfAreaTotal surfArea1 surfArea2
  have hI1 : (∫ t in (0 : ℝ)..1, (2 * Real.pi) * (t * Real.sqrt (4 * t ^ 2 + 1))) =
      (Real.pi / 6) * (Real.sqrt 5) ^ 3 - Real.pi / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => surf1_deriv t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num [Real.sq_sqrt]
  have hI2 : (∫ t in (0 : ℝ)..1, (2 * Real.pi) * (t * Real.sqrt 2)) =
      Real.pi * Real.sqrt 2 := by
    have heq : (fun t : ℝ => (2 * Real.pi) * (t * Real.sqrt 2)) =
        fun t : ℝ => (2 * Real.pi * Real.sqrt 2) * t := by
      funext t
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hI1, hI2]
  have h5 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    rw [pow_succ, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [h5]
  ring

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p4
