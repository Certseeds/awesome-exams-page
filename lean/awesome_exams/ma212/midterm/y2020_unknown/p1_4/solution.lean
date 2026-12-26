module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_4.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_4

open MeasureTheory
open scoped NNReal

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  intro F1 F2 hF1 hF2
  rcases hF1 with ⟨μ1, hμ1, hF1eq⟩
  rcases hF2 with ⟨μ2, hμ2, hF2eq⟩
  have := hμ1
  have := hμ2
  let μ : Measure ℝ := (3 / 5 : ℝ≥0) • μ1 + (2 / 5 : ℝ≥0) • μ2
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, probReal_univ, probReal_univ]
    norm_num
  refine ⟨μ, hμ, fun x => ?_⟩
  change (3 / 5 : ℝ) * F1 x - (-(2 / 5) : ℝ) * F2 x = μ.real (Set.Iic x)
  rw [hF1eq x, hF2eq x]
  have hreal : μ.real (Set.Iic x) =
      (3 / 5 : ℝ) * μ1.real (Set.Iic x) + (2 / 5 : ℝ) * μ2.real (Set.Iic x) := by
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply]
    norm_num
  rw [hreal]
  ring

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_4
