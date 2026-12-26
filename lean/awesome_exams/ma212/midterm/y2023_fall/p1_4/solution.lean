module

public import awesome_exams.ma212.midterm.y2023_fall.p1_4.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_4

open MeasureTheory

@[expose] public section

private lemma region14_measurable : MeasurableSet region14 := by
  unfold region14
  measurability

private lemma volume_region14 : (volume : Measure (ℝ × ℝ)) region14 = ENNReal.ofReal 2 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply region14_measurable]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' region14) =
      if 1 < x ∧ x < Real.exp 2 then ENNReal.ofReal (1 / x) else 0 := by
    intro x
    by_cases hx : 1 < x ∧ x < Real.exp 2
    · rw [ite_eq_left hx]
      have hpre : Prod.mk x ⁻¹' region14 = Set.Ioo (0 : ℝ) (1 / x) := by
        ext y
        constructor
        · intro hy
          have hy' : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x := by
            simpa [region14] using hy
          exact ⟨hy'.2.2.1, hy'.2.2.2⟩
        · intro hy
          have hy' : 0 < y ∧ y < 1 / x := by simpa [Set.mem_Ioo] using hy
          have hmem : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x :=
            ⟨hx.1, hx.2, hy'.1, hy'.2⟩
          simpa [region14] using hmem
      rw [hpre, Real.volume_Ioo]
      congr 1
      ring
    · rw [ite_eq_right hx]
      have hpre : Prod.mk x ⁻¹' region14 = ∅ := by
        ext y
        constructor
        · intro hy
          have hy' : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x := by
            simpa [region14] using hy
          exact hx ⟨hy'.1, hy'.2.1⟩
        · intro hy
          exact hy.elim
      rw [hpre, measure_empty]
  simp_rw [hsec]
  have hind : (fun x : ℝ =>
      if 1 < x ∧ x < Real.exp 2 then ENNReal.ofReal (1 / x) else 0) =
      (Set.Ioo (1 : ℝ) (Real.exp 2)).indicator
        (fun x : ℝ => ENNReal.ofReal (1 / x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (1 : ℝ) (Real.exp 2)
    · have hx' : 1 < x ∧ x < Real.exp 2 := by simpa [Set.mem_Ioo] using hx
      rw [Set.indicator_of_mem hx, ite_eq_left hx']
    · have hx' : ¬ (1 < x ∧ x < Real.exp 2) := by simpa [Set.mem_Ioo] using hx
      rw [Set.indicator_of_notMem hx, ite_eq_right hx']
  rw [hind, lintegral_indicator measurableSet_Ioo]
  have hexp2 : (1 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo (1 : ℝ) (Real.exp 2)) volume := by
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (1 : ℝ) (Real.exp 2)) := by
      intro x hx
      exact (continuousAt_inv₀ (by linarith [hx.1] : x ≠ 0)).continuousWithinAt
    exact (ContinuousOn.integrableOn_compact isCompact_Icc hcont).mono_set
      Set.Ioo_subset_Icc_self
  have hnneg : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) (Real.exp 2))]
      (fun x : ℝ => x⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxpos : 0 < x := by linarith [hx.1]
    exact inv_nonneg.mpr hxpos.le
  have hconv := ofReal_integral_eq_lintegral_ofReal (μ :=
      volume.restrict (Set.Ioo (1 : ℝ) (Real.exp 2))) (f := fun x : ℝ => x⁻¹) hint hnneg
  simp_rw [one_div]
  rw [← hconv]
  have hreal : ∫ x in Set.Ioo (1 : ℝ) (Real.exp 2), x⁻¹ ∂volume = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hexp2]
    rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (Real.exp_pos 2)]
    rw [div_one, Real.log_exp]
  rw [hreal]

theorem p1_4 : p1_4_stmt := by
  have hprob : IsProbabilityMeasure uniform14 := by
    constructor
    unfold uniform14
    rw [smul_apply, Measure.restrict_apply_univ, volume_region14]
    change ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 = 1
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hx2 : 2 < Real.exp 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have hmarg : ∀ x : ℝ, 1 < x → x < Real.exp 2 →
      marginalDensityX14 x = 1 / (2 * x) := by
    intro x hx1 hx2'
    unfold marginalDensityX14
    have hxpos : 0 < x := by linarith
    have hind : (fun y : ℝ => jointDensity14 x y) =
        (Set.Ioo (0 : ℝ) (1 / x)).indicator (fun _ : ℝ => (1 / 2 : ℝ)) := by
      funext y
      by_cases hy : 0 < y ∧ y < 1 / x
      · have hmem : y ∈ Set.Ioo (0 : ℝ) (1 / x) := by simpa [Set.mem_Ioo] using hy
        rw [Set.indicator_of_mem hmem]
        unfold jointDensity14
        rw [ite_eq_left ⟨hx1, hx2', hy.1, hy.2⟩]
      · have hmem : y ∉ Set.Ioo (0 : ℝ) (1 / x) := by simpa [Set.mem_Ioo] using hy
        rw [Set.indicator_of_notMem hmem]
        unfold jointDensity14
        rw [ite_eq_right]
        intro h
        exact hy ⟨h.2.2.1, h.2.2.2⟩
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const]
    rw [Real.volume_real_Ioo_of_le (by positivity : (0 : ℝ) ≤ 1 / x), smul_eq_mul]
    have hxne : x ≠ 0 := ne_of_gt hxpos
    field_simp [hxne]
    ring
  refine ⟨hprob, hmarg, ?_⟩
  have := hmarg 2 (by norm_num) hx2
  rw [this]
  norm_num

end

end awesome_exams.ma212.midterm.y2023_fall.p1_4
