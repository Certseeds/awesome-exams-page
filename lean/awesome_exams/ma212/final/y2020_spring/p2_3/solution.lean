module

public import awesome_exams.ma212.final.y2020_spring.p2_3.statement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_3

public section

open MeasureTheory

theorem p2_3 : p2_3_stmt := by
  intro Ω _ μ _ A B hA hB hPA hPB hInd
  unfold eventIndep at hInd
  have hI : μ.real (A ∩ B) = 1 / 10 := by
    rw [hInd, hPA, hPB]; norm_num
  have hcompl : (Aᶜ ∪ Bᶜ) = (A ∩ B)ᶜ := by
    ext x; simp
  rw [hcompl, measureReal_compl (hA.inter hB), probReal_univ, hI]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_3
