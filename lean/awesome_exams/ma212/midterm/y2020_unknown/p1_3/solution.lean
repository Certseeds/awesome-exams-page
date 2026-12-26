module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_3.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_3

open MeasureTheory

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro Ω _ P _ A B p1 p2 hA hB hPA hPB hindep
  unfold indepEvents13 at hindep
  have hunion : P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
    have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
    linarith
  have hcompl : P.real (A ∪ B)ᶜ = 1 - P.real (A ∪ B) := by
    have h := measureReal_add_measureReal_compl (μ := P) (s := A ∪ B) (hA.union hB)
    rw [probReal_univ] at h
    linarith
  have hset : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or]
  unfold qualifiedProb13
  rw [hset, hcompl, hunion, hindep, hPA, hPB]
  ring

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_3
