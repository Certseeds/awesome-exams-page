module

public import awesome_exams.ma212.final.y2023_spring.p2_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_1

open MeasureTheory

public section

theorem p2_1 : p2_1_stmt := by
  intro Ω _ P _ A B hA hB hPA hPB hcond
  have hInter : P.real (A ∩ B) = 1 / 5 := by
    unfold condProb21 at hcond
    rw [hPB] at hcond
    have hPBne : P.real B ≠ 0 := by rw [hPB]; norm_num
    have := hcond
    field_simp [hPBne] at this
    linarith
  have hu := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  rw [hPA, hPB, hInter] at hu
  linarith

end

end awesome_exams.ma212.final.y2023_spring.p2_1
