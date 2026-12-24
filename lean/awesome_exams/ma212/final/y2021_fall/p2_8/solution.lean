module

public import awesome_exams.ma212.final.y2021_fall.p2_8.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p2_8

open MeasureTheory ProbabilityTheory

public section

theorem p2_8 : p2_8_stmt := by
  intro Ω _ P hP X μ σ hX hσ hint hvar
  have hPX : P[X] = μ := hint
  have hcheb := meas_ge_le_variance_div_sq (μ := P) (X := X) hX (c := 3 * σ) (by positivity)
  rw [hPX, hvar] at hcheb
  have hrhs : ENNReal.ofReal (σ ^ 2 / (3 * σ) ^ 2) = ENNReal.ofReal (1 / 9) := by
    congr 1
    field_simp [hσ.ne']
    ring
  rw [hrhs] at hcheb
  have hfin : P {ω : Ω | 3 * σ ≤ |X ω - μ|} ≠ ⊤ := measure_ne_top P _
  rw [measureReal_def]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 9)] using hle

end

end awesome_exams.ma212.final.y2021_fall.p2_8
