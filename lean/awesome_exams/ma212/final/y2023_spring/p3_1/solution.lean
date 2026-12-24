module

public import awesome_exams.ma212.final.y2023_spring.p3_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p3_1

open MeasureTheory

public section

private lemma inter_probs {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω)
    (hA : P.real A = 9 / 10) (hAc : P.real Aᶜ = 1 / 10)
    (hBA : condProb31 P B A = 9 / 10)
    (hBAc : condProb31 P B Aᶜ = 1 / 10) :
    P.real (B ∩ A) = 81 / 100 ∧ P.real (B ∩ Aᶜ) = 1 / 100 := by
  constructor
  · unfold condProb31 at hBA
    rw [hA] at hBA
    have hne : P.real A ≠ 0 := by rw [hA]; norm_num
    have := hBA
    field_simp [hne] at this
    linarith
  · unfold condProb31 at hBAc
    rw [hAc] at hBAc
    have hne : P.real Aᶜ ≠ 0 := by rw [hAc]; norm_num
    have := hBAc
    field_simp [hne] at this
    linarith

theorem p3_1_1 : p3_1_1_stmt := by
  intro Ω _ P _ A B hAmeas hBmeas hA hAc hBA hBAc
  obtain ⟨hInt, _⟩ := inter_probs P A B hA hAc hBA hBAc
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := B) (t := A) hAmeas
  have hdiff : B \ A = B ∩ Aᶜ := by ext x; simp
  rw [hdiff, hInt] at hsplit
  linarith

theorem p3_1_2 : p3_1_2_stmt := by
  intro Ω _ P _ A B hAmeas hBmeas hA hAc hBA hBAc
  obtain ⟨hInt, _⟩ := inter_probs P A B hA hAc hBA hBAc
  have hPB : P.real B = 41 / 50 := by
    have hsplit := measureReal_inter_add_sdiff (μ := P) (s := B) (t := A) hAmeas
    have hdiff : B \ A = B ∩ Aᶜ := by ext x; simp
    obtain ⟨_, hIntAc⟩ := inter_probs P A B hA hAc hBA hBAc
    rw [hdiff, hInt, hIntAc] at hsplit
    linarith
  unfold condProb31
  have hinter : A ∩ B = B ∩ A := by ext x; simp [and_comm]
  rw [hinter, hInt, hPB]
  norm_num

theorem p3_1 : p3_1_stmt := ⟨p3_1_1, p3_1_2⟩

end

end awesome_exams.ma212.final.y2023_spring.p3_1
