module

public import awesome_exams.ma212.midterm.y2021_spring.p2_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_1

open MeasureTheory

@[expose] public section

private lemma real_union_formula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) (hB : MeasurableSet B) :
    P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
  have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  linarith

theorem p2_1 : p2_1_stmt := by
  intro Ω _ P _ A B C h
  rcases h with ⟨hAm, hBm, hCm, hA, hB, hC, hAB, hAC, hBC⟩
  have hAB' : P.real (A ∩ B) = 1 / 5 := by
    rw [hAB, hA, hB]
    norm_num
  have hABunion : P.real (A ∪ B) = 7 / 10 := by
    rw [real_union_formula P A B hBm, hA, hB, hAB']
    norm_num
  have hdisj : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    intro x hx hC
    rcases hx with hA | hB
    · exact (Set.disjoint_left.mp hAC) hA hC
    · exact (Set.disjoint_left.mp hBC) hB hC
  have hunion : P.real (A ∪ B ∪ C) = P.real (A ∪ B) + P.real C :=
    measureReal_union hdisj hCm
  rw [hunion, hABunion, hC]
  norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p2_1
