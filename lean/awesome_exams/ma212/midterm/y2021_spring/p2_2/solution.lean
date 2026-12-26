module

public import awesome_exams.ma212.midterm.y2021_spring.p2_2.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_2

open MeasureTheory

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  intro Ω _ P _ A B p h
  rcases h with ⟨hAm, hBm, hABeq, hA⟩
  have hcomp_set : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or]
  have hcomp : P.real (Aᶜ ∩ Bᶜ) = 1 - P.real (A ∪ B) := by
    rw [hcomp_set]
    exact probReal_compl_eq_one_sub (hAm.union hBm)
  have hunion := measureReal_union_add_inter (μ := P) (s := A) (t := B) hBm
  rw [hABeq, hcomp, hA] at hunion
  -- hunion : (1 - P.real (A ∪ B)) + P.real (A ∪ B) = p + P.real B
  linarith

end

end awesome_exams.ma212.midterm.y2021_spring.p2_2
