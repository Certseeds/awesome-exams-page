module

public import awesome_exams.ma212.final.y2020_spring.p2_7.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_7

public section

open MeasureTheory
open scoped ENNReal

private lemma hdens27 :
    (fun x : ℝ => ENNReal.ofReal (density27 x)) =
      (Set.Ioo (0 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (1 / 2)) := by
  funext x
  unfold density27
  by_cases hx : (0 : ℝ) < x ∧ x < 2
  · have hmem : x ∈ Set.Ioo (0 : ℝ) 2 := hx
    simp [hx, hmem]
  · have hnot : x ∉ Set.Ioo (0 : ℝ) 2 := by simpa [Set.mem_Ioo] using hx
    simp [hx, hnot]

private lemma measure27_eq :
    measure27 = ENNReal.ofReal (1 / 2) • volume.restrict (Set.Ioo (0 : ℝ) 2) := by
  unfold measure27
  rw [hdens27]
  rw [withDensity_indicator measurableSet_Ioo]
  rw [withDensity_const]

theorem p2_7 : p2_7_stmt := by
  constructor
  · constructor
    rw [measure27_eq]
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ]
    rw [Set.univ_inter, Real.volume_Ioo, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rw [measure27_eq]
    rw [integral_smul_measure]
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [smul_eq_mul]
    have hsub : (∫ x : ℝ, x ^ 3 ∂(volume.restrict (Set.Ioo (0 : ℝ) 2))) =
        ∫ x : ℝ in (0 : ℝ)..2, x ^ 3 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    rw [hsub, integral_pow 3]
    norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_7
