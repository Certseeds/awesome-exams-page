module

public import awesome_exams.ma212.final.y2023_spring.p2_5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_5

open MeasureTheory

public section

private instance systemMeasure25_prob : IsProbabilityMeasure systemMeasure25 := by
  constructor
  simp only [systemMeasure25, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_lifetime25 :
    ∫ b : Bool, lifetime25 b ∂systemMeasure25 = 19 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool]
  simp [systemMeasure25, lifetime25, measureReal_def, smul_apply, add_apply]
  norm_num

theorem p2_5 : p2_5_stmt := ⟨inferInstance, integral_lifetime25⟩

end

end awesome_exams.ma212.final.y2023_spring.p2_5
