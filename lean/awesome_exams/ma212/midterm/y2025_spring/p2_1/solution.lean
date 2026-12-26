module

public import awesome_exams.ma212.midterm.y2025_spring.p2_1.statement
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Aesop.Main

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_1

open MeasureTheory

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro Ω _ P _ A B h
  rcases h with ⟨hpart, hBm, hA0, hA1, hB0c, hB1c, hB2c⟩
  rcases hpart with ⟨hAm, hdisj, hcov⟩
  have hUnionA : (A 0 ∪ A 1) ∪ A 2 = Set.univ := by
    ext ω
    constructor
    · intro _; trivial
    · intro _
      rcases hcov ω with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (by simpa using hi))
      · exact Or.inl (Or.inr (by simpa using hi))
      · exact Or.inr (by simpa using hi)
  have hd01 : Disjoint (A 0) (A 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have h := hdisj 0 1 (by decide)
    have : x ∈ A 0 ∩ A 1 := ⟨hx0, hx1⟩
    rw [h] at this
    exact this
  have hd012 : Disjoint (A 0 ∪ A 1) (A 2) := by
    rw [Set.disjoint_left]
    intro x hx hx2
    rcases hx with hx0 | hx1
    · have h := hdisj 0 2 (by decide)
      have : x ∈ A 0 ∩ A 2 := ⟨hx0, hx2⟩
      rw [h] at this
      exact this
    · have h := hdisj 1 2 (by decide)
      have : x ∈ A 1 ∩ A 2 := ⟨hx1, hx2⟩
      rw [h] at this
      exact this
  have hsum01 : P.real (A 0 ∪ A 1) = P.real (A 0) + P.real (A 1) :=
    measureReal_union hd01 (hAm 1)
  have hsum012 : P.real ((A 0 ∪ A 1) ∪ A 2) =
      P.real (A 0 ∪ A 1) + P.real (A 2) :=
    measureReal_union hd012 (hAm 2)
  have hPuniv : P.real ((A 0 ∪ A 1) ∪ A 2) = 1 := by
    rw [hUnionA]
    exact probReal_univ
  have htot : P.real (A 0) + P.real (A 1) + P.real (A 2) = 1 := by
    rw [hsum012, hsum01, hA0, hA1] at hPuniv
    linarith
  have hA2 : P.real (A 2) = 3 / 10 := by
    rw [hA0, hA1] at htot
    linarith
  have hA0ne : P.real (A 0) ≠ 0 := by
    rw [hA0]; norm_num
  have hA1ne : P.real (A 1) ≠ 0 := by
    rw [hA1]; norm_num
  have hA2ne : P.real (A 2) ≠ 0 := by
    rw [hA2]; norm_num
  have hB0 : P.real (B ∩ A 0) = 1 / 50 := by
    unfold condProb21 at hB0c
    rw [hA0] at hB0c
    field_simp [hA0ne] at hB0c
    linarith
  have hB1 : P.real (B ∩ A 1) = 1 / 5 := by
    unfold condProb21 at hB1c
    rw [hA1] at hB1c
    field_simp [hA1ne] at hB1c
    linarith
  have hB2 : P.real (B ∩ A 2) = 21 / 100 := by
    unfold condProb21 at hB2c
    rw [hA2] at hB2c
    field_simp [hA2ne] at hB2c
    linarith
  have hBUnion : B = ((B ∩ A 0) ∪ (B ∩ A 1)) ∪ (B ∩ A 2) := by
    have hU := hUnionA
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hx
      have hx' : x ∈ (A 0 ∪ A 1) ∪ A 2 := by
        rw [hU]; trivial
      rcases hx' with (hx0 | hx1) | hx2
      · exact Or.inl (Or.inl ⟨hx, hx0⟩)
      · exact Or.inl (Or.inr ⟨hx, hx1⟩)
      · exact Or.inr ⟨hx, hx2⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd01B : Disjoint (B ∩ A 0) (B ∩ A 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    exact (Set.disjoint_left.mp hd01) hx0.2 hx1.2
  have hd012B : Disjoint ((B ∩ A 0) ∪ (B ∩ A 1)) (B ∩ A 2) := by
    rw [Set.disjoint_left]
    intro x hx hx2
    rcases hx with hx0 | hx1
    · have h := hdisj 0 2 (by decide)
      have : x ∈ A 0 ∩ A 2 := ⟨hx0.2, hx2.2⟩
      rw [h] at this
      exact this
    · have h := hdisj 1 2 (by decide)
      have : x ∈ A 1 ∩ A 2 := ⟨hx1.2, hx2.2⟩
      rw [h] at this
      exact this
  have hsumB01 : P.real ((B ∩ A 0) ∪ (B ∩ A 1)) =
      P.real (B ∩ A 0) + P.real (B ∩ A 1) :=
    measureReal_union hd01B (hBm.inter (hAm 1))
  have hsumB012 : P.real (((B ∩ A 0) ∪ (B ∩ A 1)) ∪ (B ∩ A 2)) =
      P.real ((B ∩ A 0) ∪ (B ∩ A 1)) + P.real (B ∩ A 2) :=
    measureReal_union hd012B (hBm.inter (hAm 2))
  have hPB : P.real B = 43 / 100 := by
    rw [hBUnion, hsumB012, hsumB01, hB0, hB1, hB2]
    norm_num
  have hPBne : P.real B ≠ 0 := by
    rw [hPB]; norm_num
  refine ⟨hA2, hPB, ?_⟩
  unfold condProb21
  rw [Set.inter_comm, hB2, hPB]
  norm_num

end

end awesome_exams.ma212.midterm.y2025_spring.p2_1
