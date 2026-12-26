module

public import awesome_exams.ma212.midterm.y2021_spring.p1_2.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_2

open MeasureTheory

@[expose] public section

private lemma real_union_formula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) (hB : MeasurableSet B) :
    P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
  have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  linarith

theorem p1_2 : p1_2_stmt := by
  intro Ω _ P _ A B C hind hA hB hC
  rcases hind with ⟨hAm, hBm, hCm, hAB, hAC, hBC, hABC⟩
  have hAB' : P.real (A ∩ B) = 1 / 15 := by
    rw [hAB, hA, hB]
    norm_num
  have hAC' : P.real (A ∩ C) = 1 / 20 := by
    rw [hAC, hA, hC]
    norm_num
  have hBC' : P.real (B ∩ C) = 1 / 12 := by
    rw [hBC, hB, hC]
    norm_num
  have hABC' : P.real (A ∩ B ∩ C) = 1 / 60 := by
    rw [hABC, hA, hB, hC]
    norm_num
  have h_union_ab : P.real (A ∪ B) = 1 / 5 + 1 / 3 - 1 / 15 := by
    rw [real_union_formula P A B hBm, hA, hB, hAB']
  have h_pre : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have h_triple : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have h_part : P.real ((A ∪ B) ∩ C) = 1 / 20 + 1 / 12 - 1 / 60 := by
    rw [h_pre]
    have h := measureReal_union_add_inter (μ := P) (s := A ∩ C) (t := B ∩ C)
      (hBm.inter hCm)
    rw [h_triple, hAC', hBC', hABC'] at h
    linarith
  have h_union_abc : P.real (A ∪ B ∪ C) =
      1 / 5 + 1 / 3 - 1 / 15 + 1 / 4 - (1 / 20 + 1 / 12 - 1 / 60) := by
    rw [real_union_formula P (A ∪ B) C hCm, h_union_ab, h_part, hC]
  rw [h_union_abc]
  norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p1_2
