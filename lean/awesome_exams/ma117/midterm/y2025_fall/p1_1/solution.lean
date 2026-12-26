module

public import awesome_exams.ma117.midterm.y2025_fall.p1_1.statement
import Mathlib.Analysis.Normed.Order.Lattice

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p1_1

public section

theorem p1_1 : p1_1_stmt := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Set.Icc (1 : ℝ) 2) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 4 - x - 1) 1)
      ((fun x : ℝ => x ^ 4 - x - 1) 2) := by
    constructor <;> norm_num
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  exact ⟨x, hx, hx0⟩

end

end awesome_exams.ma117.midterm.y2025_fall.p1_1
