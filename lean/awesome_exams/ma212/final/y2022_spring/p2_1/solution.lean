module

public import awesome_exams.ma212.final.y2022_spring.p2_1.statement
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_1

open MeasureTheory

public section

theorem p2_1 : p2_1_stmt := by
  intro Ω _ μ _ A B hA hB hPA hAB hBA
  dsimp only [prob, condProb] at hPA hAB hBA
  have hbne : μ.real B ≠ 0 := by
    intro hb
    rw [hb, div_zero] at hAB
    norm_num at hAB
  have hane : μ.real A ≠ 0 := by
    rw [Set.inter_comm B A] at hBA
    intro ha
    rw [ha, div_zero] at hBA
    norm_num at hBA
  have hx1 : μ.real (A ∩ B) = μ.real B * (1 / 5) := by
    field_simp [hbne] at hAB
    linarith
  have hx2 : μ.real (A ∩ B) = μ.real A * (3 / 10) := by
    rw [Set.inter_comm B A] at hBA
    field_simp [hane] at hBA
    linarith
  have hPA' : μ.real A = 1 - μ.real B := by
    rw [hPA, probReal_compl_eq_one_sub hB]
  change μ.real A = 2 / 5
  linarith

end

end awesome_exams.ma212.final.y2022_spring.p2_1
