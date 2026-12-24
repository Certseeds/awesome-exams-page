module

public import awesome_exams.ma212.final.y2022_fall.p1_1.statement
import Mathlib.MeasureTheory.Measure.Real
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_1

open MeasureTheory ProbabilityTheory

public section

open scoped ProbabilityTheory

private lemma cond_mul_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s t : Set Ω} (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ s t).toReal * μ.real s = μ.real (s ∩ t) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, ← ENNReal.toReal_mul]
  congr 1
  exact ProbabilityTheory.cond_mul_eq_inter hs t μ

theorem p1_1 : p1_1_stmt := by
  intro Ω _ μ _ A B hA hB h1 h2 h3
  dsimp only [condProb] at h1 h2
  have hAB1 := cond_mul_real (μ := μ) (s := B) (t := A) hB
  have hAB2 := cond_mul_real (μ := μ) (s := A) (t := B) hA
  rw [h1] at hAB1
  rw [h2] at hAB2
  rw [Set.inter_comm B A] at hAB1
  have hunion := measureReal_union_add_inter (μ := μ) (s := A) (t := B) hB
  linarith

end

end awesome_exams.ma212.final.y2022_fall.p1_1
