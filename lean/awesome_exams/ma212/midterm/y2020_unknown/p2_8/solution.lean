module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_8.statement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_8

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma volume_real_Icc_zero_two : volume.real (Set.Icc (0 : ℝ) 2) = 2 := by
  rw [Measure.real, Real.volume_Icc]
  norm_num

private lemma squareMeasure28_prob : IsProbabilityMeasure squareMeasure28 := by
  rw [isProbabilityMeasure_iff_real]
  unfold squareMeasure28
  rw [measureReal_ennreal_smul_apply]
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hrestrict : ((volume : Measure (ℝ × ℝ)).restrict
      ((Set.Icc (0 : ℝ) 2) ×ˢ (Set.Icc (0 : ℝ) 2))).real Set.univ =
      volume.real ((Set.Icc (0 : ℝ) 2) ×ˢ (Set.Icc (0 : ℝ) 2)) := by
    rw [measureReal_restrict_apply_univ]
  rw [hrestrict]
  rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod]
  rw [volume_real_Icc_zero_two]
  norm_num

theorem p2_8 : p2_8_stmt := by
  refine ⟨squareMeasure28_prob, ?_⟩
  unfold marginalDensityX28
  have hfun : (fun y : ℝ => jointDensity28 1 y) =
      (Set.Icc (0 : ℝ) 2).indicator (fun _ : ℝ => (1 / 4 : ℝ)) := by
    funext y
    unfold jointDensity28
    split_ifs with hc
    · have hmem : y ∈ Set.Icc (0 : ℝ) 2 := ⟨hc.2.2.1, hc.2.2.2⟩
      rw [Set.indicator_of_mem hmem]
    · have hmem : y ∉ Set.Icc (0 : ℝ) 2 := by
        intro hm
        exact hc ⟨by norm_num, by norm_num, hm.1, hm.2⟩
      rw [Set.indicator_of_notMem hmem]
  rw [hfun, integral_indicator measurableSet_Icc]
  rw [setIntegral_const]
  have hvol : volume.real (Set.Icc (0 : ℝ) 2) = 2 := volume_real_Icc_zero_two
  rw [hvol]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_8
