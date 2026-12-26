module

public import awesome_exams.ma212.midterm.y2023_fall.p3_2.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_2

open MeasureTheory

@[expose] public section

private lemma inter_union_eq {α : Type*} (Acc C1 C2 C3 : Set α) :
    Acc ∩ (C1 ∪ C2 ∪ C3) = (Acc ∩ C1) ∪ (Acc ∩ C2) ∪ (Acc ∩ C3) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

private lemma disjoint_inter_left {α : Type*} {A B C : Set α} (h : Disjoint B C) :
    Disjoint (A ∩ B) (A ∩ C) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hx1 hx2
  exact h hx1.2 hx2.2

private lemma disjoint_union_left {α : Type*} {A B C : Set α}
    (hA : Disjoint A C) (hB : Disjoint B C) : Disjoint (A ∪ B) C := by
  rw [Set.disjoint_left] at hA hB ⊢
  intro x hx1 hx2
  rcases hx1 with hx | hx
  · exact hA hx hx2
  · exact hB hx hx2

private lemma p32_both {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C1 C2 C3 Acc : Set Ω)
    (hSetup : insuranceSetup32 P C1 C2 C3 Acc) :
    P.real Acc = 7 / 40 ∧ condProb32 P C1 Acc = 2 / 35 := by
  rcases hSetup with
    ⟨hC1, hC2, hC3, hAcc, h12, h13, h23, hUnion, hPC1, hPC2, hPC3, hD1, hD2, hD3⟩
  have hAccEq : (Acc ∩ C1) ∪ (Acc ∩ C2) ∪ (Acc ∩ C3) = Acc := by
    rw [← inter_union_eq Acc C1 C2 C3, hUnion, Set.inter_univ]
  have hD1v : P.real (Acc ∩ C1) = 1 / 100 := by
    rw [hD1, hPC1]; norm_num
  have hD2v : P.real (Acc ∩ C2) = 3 / 40 := by
    rw [hD2, hPC2]; norm_num
  have hD3v : P.real (Acc ∩ C3) = 9 / 100 := by
    rw [hD3, hPC3]; norm_num
  have hsum : P.real Acc = P.real (Acc ∩ C1) + P.real (Acc ∩ C2) + P.real (Acc ∩ C3) := by
    have hrew : P.real Acc = P.real ((Acc ∩ C1) ∪ (Acc ∩ C2) ∪ (Acc ∩ C3)) := by
      rw [hAccEq]
    rw [hrew]
    have hunion12 : P.real ((Acc ∩ C1) ∪ (Acc ∩ C2)) =
        P.real (Acc ∩ C1) + P.real (Acc ∩ C2) :=
      measureReal_union (μ := P) (disjoint_inter_left h12) (hAcc.inter hC2)
    have hunion123 : P.real (((Acc ∩ C1) ∪ (Acc ∩ C2)) ∪ (Acc ∩ C3)) =
        P.real ((Acc ∩ C1) ∪ (Acc ∩ C2)) + P.real (Acc ∩ C3) :=
      measureReal_union (μ := P)
        (disjoint_union_left (disjoint_inter_left h13) (disjoint_inter_left h23))
        (hAcc.inter hC3)
    linarith
  have hAccVal : P.real Acc = 7 / 40 := by
    rw [hsum, hD1v, hD2v, hD3v]
    norm_num
  have hC1Acc : P.real (C1 ∩ Acc) = P.real (Acc ∩ C1) := by
    rw [Set.inter_comm]
  have hCond : condProb32 P C1 Acc = 2 / 35 := by
    unfold condProb32
    rw [hC1Acc, hD1v, hAccVal]
    norm_num
  exact ⟨hAccVal, hCond⟩

theorem p3_2_1 : p3_2_1_stmt := by
  intro Ω _ P _ C1 C2 C3 Acc hSetup
  exact (p32_both P C1 C2 C3 Acc hSetup).1

theorem p3_2_2 : p3_2_2_stmt := by
  intro Ω _ P _ C1 C2 C3 Acc hSetup
  exact (p32_both P C1 C2 C3 Acc hSetup).2

theorem p3_2 : p3_2_stmt := by
  intro Ω _ P _ C1 C2 C3 Acc hSetup
  exact p32_both P C1 C2 C3 Acc hSetup

end

end awesome_exams.ma212.midterm.y2023_fall.p3_2
