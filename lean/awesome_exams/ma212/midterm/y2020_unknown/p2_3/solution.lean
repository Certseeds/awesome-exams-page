module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_3

open MeasureTheory
open scoped ENNReal

@[expose] public section

private lemma coinTossMeasure23_univ : coinTossMeasure23 Set.univ = 1 := by
  unfold coinTossMeasure23
  rw [Measure.uniformOfFinset]
  rw [sum_apply]
  have hcard : (Finset.univ : Finset (Fin 5 → Bool)).card = 32 := by decide
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  simp only [Finset.sum_const, hcard]
  simp only [nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma coinTossMeasure23_prob : IsProbabilityMeasure coinTossMeasure23 := by
  rw [isProbabilityMeasure_iff]
  exact coinTossMeasure23_univ

private lemma coinTossMeasure23_real_card (p : (Fin 5 → Bool) → Prop) [DecidablePred p] (n : ℕ)
    (h : (Finset.univ.filter p).card = n) :
    coinTossMeasure23.real {r : Fin 5 → Bool | p r} = (n : ℝ) / 32 := by
  unfold coinTossMeasure23
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  have hcard : (Finset.univ : Finset (Fin 5 → Bool)).card = 32 := by decide
  have hfilt : @Finset.filter (Fin 5 → Bool) (fun r => r ∈ {r : Fin 5 → Bool | p r})
      (Classical.decPred _) Finset.univ = Finset.univ.filter p := by
    rw [@Finset.filter_congr_decidable (Fin 5 → Bool) Finset.univ
      (fun r => r ∈ {r : Fin 5 → Bool | p r}) (Classical.decPred _) inferInstance]
    simp only [Set.mem_ofPred_eq]
  rw [hcard, hfilt, h]
  norm_num

private lemma coinTossMeasure23_card_event :
    (Finset.univ.filter (fun r : Fin 5 → Bool => 2 ≤ heads23 r ∧ heads23 r ≤ 3)).card = 20 := by
  decide

theorem p2_3 : p2_3_stmt := by
  refine ⟨coinTossMeasure23_prob, ?_⟩
  rw [coinTossMeasure23_real_card
    (fun r : Fin 5 → Bool => 2 ≤ heads23 r ∧ heads23 r ≤ 3) 20 coinTossMeasure23_card_event]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_3
