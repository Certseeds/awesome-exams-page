module

public import awesome_exams.ma212.midterm.y2025_spring.p3_1.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false
set_option linter.style.openClassical false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_1

open MeasureTheory
open scoped Classical

@[expose] public section

private lemma injective_iff_pairwise (f : Fin 3 → Fin 9) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro h01
      exact (by decide : (0 : Fin 3) ≠ 1) (h h01)
    · intro h02
      exact (by decide : (0 : Fin 3) ≠ 2) (h h02)
    · intro h12
      exact (by decide : (1 : Fin 3) ≠ 2) (h h12)
  · rintro ⟨h01, h02, h12⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

set_option maxRecDepth 4000 in
private lemma card_injective31 :
    ((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ injective31)).card = 504 := by
  rw [Finset.filter_congr (p := fun f : Fin 3 → Fin 9 => f ∈ injective31)
    (q := fun f : Fin 3 → Fin 9 => f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)]
  · decide
  · intro f _
    simp only [injective31, Set.mem_ofPred_eq]
    exact injective_iff_pairwise f

set_option maxRecDepth 4000 in
private lemma card_firstRedAtThird31 :
    ((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ firstRedAtThird31 ∧ f ∈ injective31)).card = 80 := by
  rw [Finset.filter_congr
    (p := fun f : Fin 3 → Fin 9 => f ∈ firstRedAtThird31 ∧ f ∈ injective31)
    (q := fun f : Fin 3 → Fin 9 =>
      ¬ (f 0).val < 4 ∧ ¬ (f 1).val < 4 ∧ (f 2).val < 4 ∧
        f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)]
  · decide
  · intro f _
    simp only [Set.mem_ofPred_eq, firstRedAtThird31, isRed31, injective31]
    rw [injective_iff_pairwise f]
    tauto

set_option maxRecDepth 4000 in
private lemma card_secondWhite31 :
    ((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ secondWhite31 ∧ f ∈ injective31)).card = 168 := by
  rw [Finset.filter_congr
    (p := fun f : Fin 3 → Fin 9 => f ∈ secondWhite31 ∧ f ∈ injective31)
    (q := fun f : Fin 3 → Fin 9 =>
      (4 ≤ (f 1).val ∧ (f 1).val < 7) ∧
        f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)]
  · decide
  · intro f _
    simp only [Set.mem_ofPred_eq, secondWhite31, isWhite31, injective31]
    rw [injective_iff_pairwise f]

set_option maxRecDepth 4000 in
private lemma card_firstBlackSecondWhite31 :
    ((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => (f ∈ firstBlack31 ∧ f ∈ secondWhite31) ∧ f ∈ injective31)).card = 42 := by
  rw [Finset.filter_congr
    (p := fun f : Fin 3 → Fin 9 => (f ∈ firstBlack31 ∧ f ∈ secondWhite31) ∧ f ∈ injective31)
    (q := fun f : Fin 3 → Fin 9 =>
      7 ≤ (f 0).val ∧ (4 ≤ (f 1).val ∧ (f 1).val < 7) ∧
        f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)]
  · decide
  · intro f _
    simp only [Set.mem_ofPred_eq, firstBlack31, secondWhite31, isBlack31,
      isWhite31, injective31]
    rw [injective_iff_pairwise f]
    tauto

set_option maxRecDepth 4000 in
private lemma card_exactlyOneEach31 :
    ((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ exactlyOneEach31 ∧ f ∈ injective31)).card = 144 := by
  rw [Finset.filter_congr
    (p := fun f : Fin 3 → Fin 9 => f ∈ exactlyOneEach31 ∧ f ∈ injective31)
    (q := fun f : Fin 3 → Fin 9 =>
      (∃ r w b : Fin 3, r ≠ w ∧ r ≠ b ∧ w ≠ b ∧
        (f r).val < 4 ∧ (4 ≤ (f w).val ∧ (f w).val < 7) ∧ 7 ≤ (f b).val) ∧
        f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2)]
  · decide
  · intro f _
    simp only [Set.mem_ofPred_eq, exactlyOneEach31, isRed31, isWhite31,
      isBlack31, injective31]
    rw [injective_iff_pairwise f]

private lemma real_apply_eq_card (S : Set (Fin 3 → Fin 9)) :
    drawMeasure31.real S =
      ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
        (fun f => f ∈ S)).card : ℕ) : ℝ) / 729 := by
  unfold drawMeasure31
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  have hcard : ((Finset.univ : Finset (Fin 3 → Fin 9)).card) = 729 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  simp [hcard]

private lemma real_injective31 : drawMeasure31.real injective31 = 56 / 81 := by
  rw [real_apply_eq_card]
  have hcard : ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ injective31)).card : ℕ) : ℝ) = 504 := by
    exact_mod_cast card_injective31
  rw [hcard]
  norm_num

private lemma drawProb_firstRedAtThird : drawProb31 firstRedAtThird31 = 10 / 63 := by
  unfold drawProb31
  rw [real_apply_eq_card]
  have hcard : ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ firstRedAtThird31 ∧ f ∈ injective31)).card : ℕ) : ℝ) = 80 := by
    exact_mod_cast card_firstRedAtThird31
  rw [real_injective31]
  simp [hcard]
  norm_num

private lemma drawProb_secondWhite : drawProb31 secondWhite31 = 1 / 3 := by
  unfold drawProb31
  rw [real_apply_eq_card]
  have hcard : ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ secondWhite31 ∧ f ∈ injective31)).card : ℕ) : ℝ) = 168 := by
    exact_mod_cast card_secondWhite31
  rw [real_injective31]
  simp [hcard]
  norm_num

private lemma drawProb_firstBlackSecondWhite :
    drawProb31 (firstBlack31 ∩ secondWhite31) = 1 / 12 := by
  unfold drawProb31
  rw [real_apply_eq_card]
  have hcard : ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => (f ∈ firstBlack31 ∧ f ∈ secondWhite31) ∧ f ∈ injective31)).card : ℕ) : ℝ) = 42 := by
    exact_mod_cast card_firstBlackSecondWhite31
  rw [real_injective31]
  simp [hcard]
  norm_num

private lemma drawProb_exactlyOneEach : drawProb31 exactlyOneEach31 = 2 / 7 := by
  unfold drawProb31
  rw [real_apply_eq_card]
  have hcard : ((((Finset.univ : Finset (Fin 3 → Fin 9)).filter
      (fun f => f ∈ exactlyOneEach31 ∧ f ∈ injective31)).card : ℕ) : ℝ) = 144 := by
    exact_mod_cast card_exactlyOneEach31
  rw [real_injective31]
  simp [hcard]
  norm_num

theorem p3_1_1 : p3_1_1_stmt := by
  haveI hprob : IsProbabilityMeasure drawMeasure31 := by
    rw [isProbabilityMeasure_iff_real]
    unfold drawMeasure31
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    simp [ENNReal.toReal_div]
  exact ⟨hprob, real_injective31, drawProb_firstRedAtThird⟩

theorem p3_1_2 : p3_1_2_stmt := by
  refine ⟨drawProb_secondWhite, ?_⟩
  unfold condProb31
  rw [drawProb_firstBlackSecondWhite, drawProb_secondWhite]
  norm_num

theorem p3_1_3 : p3_1_3_stmt := drawProb_exactlyOneEach

theorem p3_1 : p3_1_stmt := ⟨p3_1_1, p3_1_2, p3_1_3⟩

end

end awesome_exams.ma212.midterm.y2025_spring.p3_1
