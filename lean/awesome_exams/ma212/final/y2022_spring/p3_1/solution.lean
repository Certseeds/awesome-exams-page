module

public import awesome_exams.ma212.final.y2022_spring.p3_1.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_1

open MeasureTheory
open scoped ENNReal

public section

private lemma dieMeasure31_real_filter (p : Outcome31 → Prop) [DecidablePred p] :
    dieMeasure31.real {x | p x} = ((Finset.univ.filter p).card : ℝ) / 36 := by
  have hset : {x : Outcome31 | p x} = ↑(Finset.univ.filter p) := by
    ext x
    simp
  unfold dieMeasure31
  rw [Measure.real, smul_apply, hset, Measure.count_apply_finset, smul_eq_mul]
  have hcast : (↑(Finset.univ.filter p).card : ℝ≥0∞) =
      ENNReal.ofReal ((Finset.univ.filter p).card : ℝ) := by
    rw [← ENNReal.ofReal_natCast]
  rw [hcast]
  have hinv : ((36 : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((1 : ℝ) / 36) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hinv, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 36),
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma card_A_inter_C :
    (Finset.univ.filter (fun x : Outcome31 =>
      dieSum31 x = 3 ∧ (face31 x.1 = 1 ∨ face31 x.2 = 1))).card = 2 := by
  decide

private lemma card_B_inter_C :
    (Finset.univ.filter (fun x : Outcome31 =>
      dieSum31 x = 7 ∧ (face31 x.1 = 1 ∨ face31 x.2 = 1))).card = 2 := by
  decide

private lemma card_A :
    (Finset.univ.filter (fun x : Outcome31 => dieSum31 x = 3)).card = 2 := by
  decide

private lemma card_C :
    (Finset.univ.filter (fun x : Outcome31 =>
      face31 x.1 = 1 ∨ face31 x.2 = 1)).card = 11 := by
  decide

theorem p3_1_1 : p3_1_1_stmt := by
  change condProb31 dieMeasure31 eventA31 eventC31 = 2 / 11
  unfold condProb31
  have hinter : eventA31 ∩ eventC31 =
      {x : Outcome31 | dieSum31 x = 3 ∧ (face31 x.1 = 1 ∨ face31 x.2 = 1)} := by
    ext x; simp [eventA31, eventC31]
  have hC : eventC31 = {x : Outcome31 | face31 x.1 = 1 ∨ face31 x.2 = 1} := rfl
  rw [hinter, hC, dieMeasure31_real_filter, dieMeasure31_real_filter,
    card_A_inter_C, card_C]
  norm_num

theorem p3_1_2 : p3_1_2_stmt := by
  change condProb31 dieMeasure31 eventB31 eventC31 = 2 / 11
  unfold condProb31
  have hinter : eventB31 ∩ eventC31 =
      {x : Outcome31 | dieSum31 x = 7 ∧ (face31 x.1 = 1 ∨ face31 x.2 = 1)} := by
    ext x; simp [eventB31, eventC31]
  have hC : eventC31 = {x : Outcome31 | face31 x.1 = 1 ∨ face31 x.2 = 1} := rfl
  rw [hinter, hC, dieMeasure31_real_filter, dieMeasure31_real_filter,
    card_B_inter_C, card_C]
  norm_num

theorem p3_1_3 : p3_1_3_stmt := by
  have hAprob : prob31 dieMeasure31 eventA31 = 1 / 18 := by
    unfold prob31
    have hA : eventA31 = {x : Outcome31 | dieSum31 x = 3} := rfl
    rw [hA, dieMeasure31_real_filter, card_A]
    norm_num
  have hCprob : prob31 dieMeasure31 eventC31 = 11 / 36 := by
    unfold prob31
    have hC : eventC31 = {x : Outcome31 | face31 x.1 = 1 ∨ face31 x.2 = 1} := rfl
    rw [hC, dieMeasure31_real_filter, card_C]
    norm_num
  have hACprob : dieMeasure31.real (eventA31 ∩ eventC31) = 1 / 18 := by
    have hinter : eventA31 ∩ eventC31 =
        {x : Outcome31 | dieSum31 x = 3 ∧ (face31 x.1 = 1 ∨ face31 x.2 = 1)} := by
      ext x; simp [eventA31, eventC31]
    rw [hinter, dieMeasure31_real_filter, card_A_inter_C]
    norm_num
  dsimp only [prob31] at hAprob hCprob
  refine ⟨hAprob, hCprob, ?_⟩
  intro hind
  unfold indepEvents31 at hind
  rw [hACprob, hAprob, hCprob] at hind
  norm_num at hind

theorem p3_1 : p3_1_stmt := ⟨p3_1_1, p3_1_2, p3_1_3⟩

end

end awesome_exams.ma212.final.y2022_spring.p3_1
