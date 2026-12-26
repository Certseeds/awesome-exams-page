module

public import awesome_exams.ma212.midterm.y2023_fall.p2_5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_5

open MeasureTheory
open scoped Classical

@[expose] public section

private lemma card_eventA25 :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter
      (fun ω => ω ∈ eventA25)).card = 45 := by
  rw [Finset.filter_congr (p := fun ω : Fin 10 → Bool => ω ∈ eventA25)
    (q := fun ω : Fin 10 → Bool =>
      ((Finset.univ : Finset (Fin 10)).filter (fun i : Fin 10 => ω i = true)).card = 2)]
  · decide
  · intro ω _
    rfl

set_option maxRecDepth 4000 in
private lemma card_inter25 :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter
      (fun ω => ω ∈ eventA25 ∧ ω ∈ eventB25)).card = 10 := by
  rw [Finset.filter_congr
    (p := fun ω : Fin 10 → Bool => ω ∈ eventA25 ∧ ω ∈ eventB25)
    (q := fun ω : Fin 10 → Bool =>
      ((Finset.univ : Finset (Fin 10)).filter (fun i : Fin 10 => ω i = true)).card = 2 ∧
        (∀ i : Fin 10, i.val < 5 → ω i = false))]
  · decide
  · intro ω _
    simp only [eventA25, eventB25, Set.mem_ofPred_eq]

theorem p2_5 : p2_5_stmt := by
  haveI hprob : IsProbabilityMeasure coinMeasure25 := by
    rw [isProbabilityMeasure_iff_real]
    unfold coinMeasure25
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div]
  have hm_A : coinMeasure25.real eventA25 = 45 / 1024 := by
    unfold coinMeasure25
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_eventA25]
  have hm_inter : coinMeasure25.real (eventA25 ∩ eventB25) = 10 / 1024 := by
    unfold coinMeasure25
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div, card_inter25]
  refine ⟨hprob, ?_, ?_⟩
  · rw [hm_A]
    norm_num
  · rw [hm_inter, hm_A]
    norm_num

end

end awesome_exams.ma212.midterm.y2023_fall.p2_5
