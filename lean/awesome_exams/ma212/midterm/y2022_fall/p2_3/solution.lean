module

public import awesome_exams.ma212.midterm.y2022_fall.p2_3.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_3

open MeasureTheory

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  intro Ω _ P _ A B _ hBm hPA hc1 hc2
  unfold condProb23 at hc1 hc2
  have hAne : P.real A ≠ 0 := by rw [hPA]; norm_num
  rw [div_eq_iff hAne] at hc1
  have hInt : P.real (A ∩ B) = 1 / 12 := by
    rw [hPA] at hc1
    norm_num at hc1 ⊢
    exact hc1
  have hBA : P.real (B ∩ A) = 1 / 12 := by
    simpa [Set.inter_comm] using hInt
  have hBne : P.real B ≠ 0 := by
    intro h0
    rw [h0, hBA] at hc2
    norm_num at hc2
  rw [div_eq_iff hBne] at hc2
  have hB : P.real B = 1 / 6 := by linarith
  have hunion : P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
    have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hBm
    linarith
  have hU : P.real (A ∪ B) = 1 / 3 := by linarith
  exact ⟨hInt, hB, hU⟩

end

end awesome_exams.ma212.midterm.y2022_fall.p2_3
