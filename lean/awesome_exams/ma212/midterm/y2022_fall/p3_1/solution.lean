module

public import awesome_exams.ma212.midterm.y2022_fall.p3_1.statement
import Aesop.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_1

open MeasureTheory

@[expose] public section

private lemma assumptions31_values {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) (p : ℝ) (h : Assumptions31 P A B p) :
    P.real (A ∩ B) = p ^ 2 ∧ P.real B = p / 2 + p ^ 2 / 2 := by
  rcases h with ⟨hAm, hBm, hp0, hp1, hPA, hcondA, hcondAc⟩
  unfold condProb31 at hcondA hcondAc
  have hAne : P.real A ≠ 0 := by rw [hPA]; exact ne_of_gt hp0
  rw [div_eq_iff hAne] at hcondA
  have hAB : P.real (A ∩ B) = p ^ 2 := by
    rw [hPA] at hcondA
    simpa [pow_two] using hcondA
  have hAc : P.real Aᶜ = 1 - p := by
    rw [measureReal_compl (μ := P) hAm, probReal_univ, hPA]
  have hAcne : P.real Aᶜ ≠ 0 := by rw [hAc]; linarith
  rw [div_eq_iff hAcne] at hcondAc
  rw [hAc] at hcondAc
  have hAcB : P.real (Aᶜ ∩ B) = p / 2 * (1 - p) := hcondAc
  have hBeq : B = (A ∩ B) ∪ (Aᶜ ∩ B) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ B) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.1 hx1.1
  have hBval : P.real B = P.real (A ∩ B) + P.real (Aᶜ ∩ B) := by
    conv_lhs => rw [hBeq]
    exact measureReal_union hdisj (hAm.compl.inter hBm)
  have hB : P.real B = p / 2 + p ^ 2 / 2 := by
    rw [hBval, hAB, hAcB]
    ring
  exact ⟨hAB, hB⟩

theorem p3_1_1 : p3_1_1_stmt := by
  intro Ω _ P _ A B p h
  rcases h with ⟨hAm, hBm, hp0, hp1, hPA, hcA, hcAc⟩
  have hv := assumptions31_values P A B p ⟨hAm, hBm, hp0, hp1, hPA, hcA, hcAc⟩
  have hunion : P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
    have hu := measureReal_union_add_inter (μ := P) (s := A) (t := B) hBm
    linarith
  rw [hunion, hPA, hv.2, hv.1]
  ring

theorem p3_1_2 : p3_1_2_stmt := by
  intro Ω _ P _ A B p h
  rcases h with ⟨hAm, hBm, hp0, hp1, hPA, hcA, hcAc⟩
  have hv := assumptions31_values P A B p ⟨hAm, hBm, hp0, hp1, hPA, hcA, hcAc⟩
  unfold condProb31
  have hBA : P.real (B ∩ A) = p ^ 2 := by
    simpa [Set.inter_comm] using hv.1
  have hden : p / 2 + p ^ 2 / 2 ≠ 0 := by nlinarith [hp0, sq_nonneg p]
  have h1p : 1 + p ≠ 0 := by nlinarith [hp0]
  rw [hBA, hv.2]
  field_simp [hden, h1p]

theorem p3_1 : p3_1_stmt := by
  intro Ω _ P _ A B p h
  exact ⟨p3_1_1 P A B p h, p3_1_2 P A B p h⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p3_1
