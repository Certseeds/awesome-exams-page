module

public import awesome_exams.ma212.final.y2021_fall.p2_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p2_2

open MeasureTheory ProbabilityTheory

public section

theorem p2_2 : p2_2_stmt := by
  change (earlyPairs10.card : ℝ) / (orderedPairs10.card : ℝ) = (2 : ℝ) / 15
  have h1 : orderedPairs10.card = 90 := by decide
  have h2 : earlyPairs10.card = 12 := by decide
  rw [h1, h2]
  norm_num

end

end awesome_exams.ma212.final.y2021_fall.p2_2
