module

public import awesome_exams.ma212.midterm.y2022_fall.p1_2.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_2

open MeasureTheory

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  intro Ω _ P _ A B _ hB hPB hcond hABu
  unfold condProb12 at hcond
  rw [hPB] at hcond
  have hden : (7 / 10 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_iff hden] at hcond
  have hBA : P.real (B ∩ A) = 7 / 25 := by
    norm_num at hcond ⊢
    exact hcond
  have hInt : P.real (A ∩ B) = 7 / 25 := by
    simpa [Set.inter_comm] using hBA
  have hunion : P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
    have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
    linarith
  have hA : P.real A = 19 / 50 := by linarith
  refine ⟨hInt, hA, ?_, ?_⟩
  · rw [hInt]
    norm_num
  · rw [hInt, hA, hPB]
    norm_num

end

end awesome_exams.ma212.midterm.y2022_fall.p1_2
