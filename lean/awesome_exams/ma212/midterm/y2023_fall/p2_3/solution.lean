module

public import awesome_exams.ma212.midterm.y2023_fall.p2_3.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_3

open MeasureTheory
open scoped Classical

@[expose] public section

private lemma card_distinct23 :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun p => p ∈ distinctDraw23)).card = 30 := by
  rw [Finset.filter_congr (p := fun p : Fin 6 × Fin 6 => p ∈ distinctDraw23)
    (q := fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)]
  · decide
  · intro p _
    simp [distinctDraw23]

private lemma card_bothRed23 :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun p => p ∈ bothRed23 ∧ p ∈ distinctDraw23)).card = 6 := by
  rw [Finset.filter_congr
    (p := fun p : Fin 6 × Fin 6 => p ∈ bothRed23 ∧ p ∈ distinctDraw23)
    (q := fun p : Fin 6 × Fin 6 => p.1.val < 3 ∧ p.2.val < 3 ∧ p.1 ≠ p.2)]
  · decide
  · intro p _
    simp only [bothRed23, distinctDraw23, Set.mem_ofPred_eq, and_assoc]

theorem p2_3 : p2_3_stmt := by
  haveI hprob : IsProbabilityMeasure drawMeasure23 := by
    rw [isProbabilityMeasure_iff_real]
    unfold drawMeasure23
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div]
  have hm_distinct : drawMeasure23.real distinctDraw23 = 30 / 36 := by
    unfold drawMeasure23
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_distinct23]
  have hm_inter : drawMeasure23.real (bothRed23 ∩ distinctDraw23) = 6 / 36 := by
    unfold drawMeasure23
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_bothRed23]
  refine ⟨hprob, ?_, ?_⟩
  · rw [hm_distinct]
    norm_num
  · rw [hm_inter, hm_distinct]
    norm_num

end

end awesome_exams.ma212.midterm.y2023_fall.p2_3
