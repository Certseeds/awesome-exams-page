module

public import awesome_exams.ma212.midterm.y2022_fall.p2_9.statement
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_9

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma region29_measurable : MeasurableSet region29 := by
  unfold region29
  measurability

private lemma volume_region29 : (volume : Measure (ℝ × ℝ)) region29 = ENNReal.ofReal 2 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply region29_measurable]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' region29) =
      if 1 < x ∧ x < Real.exp 2 then ENNReal.ofReal (1 / x) else 0 := by
    intro x
    by_cases hx : 1 < x ∧ x < Real.exp 2
    · rw [ite_eq_left hx]
      have hpre : Prod.mk x ⁻¹' region29 = Set.Ioo (0 : ℝ) (1 / x) := by
        ext y
        constructor
        · intro hy
          have hy' : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x := by
            simpa [region29] using hy
          exact ⟨hy'.2.2.1, hy'.2.2.2⟩
        · intro hy
          have hy' : 0 < y ∧ y < 1 / x := by simpa [Set.mem_Ioo] using hy
          have hmem : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x :=
            ⟨hx.1, hx.2, hy'.1, hy'.2⟩
          simpa [region29] using hmem
      rw [hpre, Real.volume_Ioo]
      congr 1
      ring
    · rw [ite_eq_right hx]
      have hpre : Prod.mk x ⁻¹' region29 = ∅ := by
        ext y
        constructor
        · intro hy
          have hy' : 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x := by
            simpa [region29] using hy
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

private lemma uniformD29_prob : IsProbabilityMeasure uniformD29 := by
  constructor
  unfold uniformD29
  rw [smul_apply, Measure.restrict_apply_univ, volume_region29]
  change ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 2 = 1
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma uniformD29_eq_withDensity :
    uniformD29 = volume.withDensity
      (fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity29 p.1 p.2)) := by
  unfold uniformD29 jointDensity29
  have hfun : (fun p : ℝ × ℝ => ENNReal.ofReal
      (if 1 < p.1 ∧ p.1 < Real.exp 2 ∧ 0 < p.2 ∧ p.2 < 1 / p.1 then (1 / 2 : ℝ) else 0)) =
      region29.indicator (fun _ : ℝ × ℝ => ENNReal.ofReal (1 / 2 : ℝ)) := by
    funext p
    by_cases hp : p ∈ region29
    · have hp' : 1 < p.1 ∧ p.1 < Real.exp 2 ∧ 0 < p.2 ∧ p.2 < 1 / p.1 := by
        simpa [region29] using hp
      rw [Set.indicator_of_mem hp, ite_eq_left hp']
    · have hp' : ¬ (1 < p.1 ∧ p.1 < Real.exp 2 ∧ 0 < p.2 ∧ p.2 < 1 / p.1) := by
        intro h
        exact hp (by simpa [region29] using h)
      rw [Set.indicator_of_notMem hp, ite_eq_right hp']
      simp
  rw [hfun, withDensity_indicator region29_measurable, withDensity_const]

private lemma marginalDensityX29_eq {x : ℝ} (hx1 : 1 < x) (hx2' : x < Real.exp 2) :
    marginalDensityX29 x = 1 / (2 * x) := by
  unfold marginalDensityX29
  have hxpos : 0 < x := by linarith
  have hind : (fun y : ℝ => jointDensity29 x y) =
      (Set.Ioo (0 : ℝ) (1 / x)).indicator (fun _ : ℝ => (1 / 2 : ℝ)) := by
    funext y
    by_cases hy : 0 < y ∧ y < 1 / x
    · have hmem : y ∈ Set.Ioo (0 : ℝ) (1 / x) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_mem hmem]
      unfold jointDensity29
      rw [ite_eq_left ⟨hx1, hx2', hy.1, hy.2⟩]
    · have hmem : y ∉ Set.Ioo (0 : ℝ) (1 / x) := by simpa [Set.mem_Ioo] using hy
      rw [Set.indicator_of_notMem hmem]
      unfold jointDensity29
      rw [ite_eq_right]
      intro h
      exact hy ⟨h.2.2.1, h.2.2.2⟩
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const]
  rw [Real.volume_real_Ioo_of_le (by positivity : (0 : ℝ) ≤ 1 / x), smul_eq_mul]
  have hxne : x ≠ 0 := ne_of_gt hxpos
  field_simp [hxne]
  ring

private lemma marginalDensityX29_two : marginalDensityX29 2 = 1 / 4 := by
  have hx2 : (2 : ℝ) < Real.exp 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have h := marginalDensityX29_eq (x := 2) (by norm_num) hx2
  rw [h]
  norm_num

private lemma condDensityYGivenX29_two_all {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / 2) :
    condDensityYGivenX29 y 2 = 2 := by
  have hx2 : (2 : ℝ) < Real.exp 2 := by
    have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have hjoint : jointDensity29 2 y = 1 / 2 := by
    unfold jointDensity29
    rw [ite_eq_left ⟨by norm_num, hx2, hy0, hy2⟩]
  unfold condDensityYGivenX29
  rw [hjoint, marginalDensityX29_two]
  norm_num

theorem p2_9 : p2_9_stmt := by
  refine ⟨uniformD29_prob, uniformD29_eq_withDensity, ?_, marginalDensityX29_two,
    ?_, ?_⟩
  · intro x hx1 hx2
    exact marginalDensityX29_eq hx1 hx2
  · exact condDensityYGivenX29_two_all (by norm_num) (by norm_num)
  · intro y hy0 hy2
    exact condDensityYGivenX29_two_all hy0 hy2

end

end awesome_exams.ma212.midterm.y2022_fall.p2_9
