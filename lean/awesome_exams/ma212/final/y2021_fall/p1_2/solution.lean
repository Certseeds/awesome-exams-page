module

public import awesome_exams.ma212.final.y2021_fall.p1_2.statement
import Mathlib.Algebra.BigOperators.Fin

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p1_2

open MeasureTheory

public section

theorem p1_2 : p1_2_stmt := by
  intro p hp hsum hmean hvar
  have hsum' : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  have hmean' : -p 0 + p 2 = (1 : ℝ) / 10 := by
    simpa [meanOf, xVal, Fin.sum_univ_three] using hmean
  have hvar' : p 0 * ((-1 - meanOf p) ^ 2) + p 1 * ((0 - meanOf p) ^ 2) +
      p 2 * ((1 - meanOf p) ^ 2) = (89 : ℝ) / 100 := by
    simpa [varOf, xVal, Fin.sum_univ_three] using hvar
  rw [hmean] at hvar'
  have hvar'' : (121 : ℝ) / 100 * p 0 + (1 : ℝ) / 100 * p 1 +
      (81 : ℝ) / 100 * p 2 = (89 : ℝ) / 100 := by
    linarith [hvar']
  have hp0 : p 0 = (2 : ℝ) / 5 := by linarith
  have hp2 : p 2 = (1 : ℝ) / 2 := by linarith
  have hp1 : p 1 = (1 : ℝ) / 10 := by linarith
  exact ⟨hp0, hp1, hp2⟩

end

end awesome_exams.ma212.final.y2021_fall.p1_2
