module

public import awesome_exams.ma101a.final.y2020_fall.p2.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p2

open Filter
open scoped Topology

public section

/-- 第 2 题：$\lim_{n\to\infty}\cos\frac1n=1$。 -/
theorem p2 : p2_stmt := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcos : Tendsto Real.cos (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa using Real.continuous_cos.tendsto 0
  exact hcos.comp h

end

end awesome_exams.ma101a.final.y2020_fall.p2
