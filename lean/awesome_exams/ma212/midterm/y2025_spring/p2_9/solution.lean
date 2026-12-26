module

public import awesome_exams.ma212.midterm.y2025_spring.p2_9.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_9

open MeasureTheory

@[expose] public section

private lemma card_z29 :
    ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
      (fun p => zVal29 p = 2)).card = 2 := by
  rw [Finset.filter_congr (p := fun p : Fin 2 × Fin 2 => zVal29 p = 2)
    (q := fun p : Fin 2 × Fin 2 => p.1.val + p.2.val = 1)]
  · decide
  · intro p _
    simp only [zVal29, xVal29, yVal29]
    constructor
    · intro h
      have h' : ((p.1.val : ℝ) + (p.2.val : ℝ)) = 1 := by linarith
      exact_mod_cast h'
    · intro h
      have h' : ((p.1.val + p.2.val : ℕ) : ℝ) = 1 := by exact_mod_cast h
      push_cast at h'
      linarith

theorem p2_9 : p2_9_stmt := by
  haveI hprob : IsProbabilityMeasure space29 := by
    rw [isProbabilityMeasure_iff_real]
    unfold space29
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div]
  refine ⟨hprob, ?_⟩
  unfold space29
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp [ENNReal.toReal_div, card_z29]
  norm_num

end

end awesome_exams.ma212.midterm.y2025_spring.p2_9
