module

public import awesome_exams.ma212.midterm.y2021_spring.p2_9.statement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_9

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma uniform03_real_apply {s : Set ℝ} (hs : MeasurableSet s) :
    uniform03_29.real s =
      (1 / 3) * volume.real (s ∩ Set.Icc (0 : ℝ) 3) := by
  unfold uniform03_29
  rw [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [measureReal_restrict_apply hs]

private lemma uniform03_prob : IsProbabilityMeasure uniform03_29 := by
  rw [isProbabilityMeasure_iff_real]
  unfold uniform03_29
  rw [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [measureReal_restrict_apply_univ]
  rw [Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma uniform03_real_Iic_one : uniform03_29.real (Set.Iic (1 : ℝ)) = 1 / 3 := by
  rw [uniform03_real_apply measurableSet_Iic]
  have hset : Set.Iic (1 : ℝ) ∩ Set.Icc (0 : ℝ) 3 = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, le_trans h2 (by norm_num)⟩
  rw [hset, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

theorem p2_9 : p2_9_stmt := by
  haveI hprob : IsProbabilityMeasure uniform03_29 := uniform03_prob
  haveI hP : IsProbabilityMeasure joint29 := by
    unfold joint29
    infer_instance
  refine ⟨hP, ?_⟩
  unfold joint29
  have hset : {p : ℝ × ℝ | max p.1 p.2 ≤ 1} =
      Set.Iic (1 : ℝ) ×ˢ Set.Iic (1 : ℝ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic]
    constructor
    · intro h
      exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact max_le h1 h2
  rw [hset, measureReal_prod_prod]
  rw [uniform03_real_Iic_one]
  norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p2_9
