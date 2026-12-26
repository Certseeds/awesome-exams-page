module

public import awesome_exams.ma212.midterm.y2023_fall.p2_2.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_2

open MeasureTheory
open scoped Classical

@[expose] public section

private lemma card_eachTwo22 :
    ((Finset.univ : Finset (Fin 6 → Fin 3)).filter (fun f => f ∈ eachTwo22)).card = 90 := by
  rw [Finset.filter_congr (p := fun f : Fin 6 → Fin 3 => f ∈ eachTwo22)
    (q := fun f : Fin 6 → Fin 3 =>
      ∀ p : Fin 3, ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 => f j = p)).card = 2)]
  · decide
  · intro f _
    rfl

private lemma card_inter22 :
    ((Finset.univ : Finset (Fin 6 → Fin 3)).filter
      (fun f => f ∈ atLeastOnePair22 ∧ f ∈ eachTwo22)).card = 42 := by
  rw [Finset.filter_congr
    (p := fun f : Fin 6 → Fin 3 => f ∈ atLeastOnePair22 ∧ f ∈ eachTwo22)
    (q := fun f : Fin 6 → Fin 3 =>
      (∃ p : Fin 3, ∃ j k : Fin 6, j ≠ k ∧ f j = p ∧ f k = p ∧ j.val / 2 = k.val / 2) ∧
        (∀ p : Fin 3, ((Finset.univ : Finset (Fin 6)).filter (fun j : Fin 6 => f j = p)).card = 2))]
  · decide
  · intro f _
    simp only [eachTwo22, atLeastOnePair22, Set.mem_ofPred_eq]

theorem p2_2 : p2_2_stmt := by
  haveI hprob : IsProbabilityMeasure assignmentMeasure22 := by
    rw [isProbabilityMeasure_iff_real]
    unfold assignmentMeasure22
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div]
  have hm_each : assignmentMeasure22.real eachTwo22 = 90 / 729 := by
    unfold assignmentMeasure22
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_eachTwo22]
  have hm_inter : assignmentMeasure22.real (atLeastOnePair22 ∩ eachTwo22) = 42 / 729 := by
    unfold assignmentMeasure22
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_inter22]
  refine ⟨hprob, ?_, ?_⟩
  · rw [hm_each]
    norm_num
  · rw [hm_inter, hm_each]
    norm_num

end

end awesome_exams.ma212.midterm.y2023_fall.p2_2
