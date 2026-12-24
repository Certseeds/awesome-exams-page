module

public import awesome_exams.ma212.final.y2021_fall.p2_1.statement
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p2_1

open MeasureTheory ProbabilityTheory

public section

theorem p2_1 : p2_1_stmt := by
  intro Ω _ μ hμ A B C hA hB hC hPA hcond
  unfold condProbReal at hcond
  rw [hPA] at hcond
  have hAne : μ.real A ≠ 0 := by rw [hPA]; norm_num
  have hinter : μ.real (A ∩ (B ∩ C)) = (1 : ℝ) / 32 := by
    field_simp [hAne] at hcond
    linarith
  have hinter' : μ.real (A ∩ B ∩ C) = (1 : ℝ) / 32 := by
    simpa [Set.inter_assoc] using hinter
  have hmeas : MeasurableSet (A ∩ B ∩ C) := (hA.inter hB).inter hC
  have hcompl := measureReal_compl (μ := μ) hmeas
  rw [probReal_univ] at hcompl
  linarith

end

end awesome_exams.ma212.final.y2021_fall.p2_1
