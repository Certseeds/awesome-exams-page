module

public import awesome_exams.ma212.final.y2021_fall.p3_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p3_1

open MeasureTheory ProbabilityTheory

public section

theorem p3_1 : p3_1_stmt := by
  have htot : Fintype.card Occupancy31 = 20 := by decide
  have h1 : (Finset.univ.filter (fun n : Occupancy31 => maxLoad31 n = 1)).card = 4 := by
    decide
  have h2 : (Finset.univ.filter (fun n : Occupancy31 => maxLoad31 n = 2)).card = 12 := by
    decide
  have h3 : (Finset.univ.filter (fun n : Occupancy31 => maxLoad31 n = 3)).card = 4 := by
    decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [prob31, htot, h1, h2, h3] <;> norm_num

end

end awesome_exams.ma212.final.y2021_fall.p3_1
