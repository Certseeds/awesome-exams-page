module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第四大题

题面：计算定积分 `∫₀¹ (1 + x)² (1 - x)^5 dx`。

答案：`37/168`。
建模要点：直接展开多项式（或作代换 `u = 1 - x`）逐项积分：
`∫₀¹ (2 - u)² u^5 du = 4/6 - 4/7 + 1/8 = 37/168`。
官方答案附带的“令 `x = tan θ`”提示对此题并不自然（该项为多项式积分，无需三角代换），
建模时忽略该提示，直接使用多项式积分结论。
-/

/-- 第四大题：定积分值为 `37/168`。 -/
abbrev p4_stmt : Prop :=
  ∫ x in (0 : ℝ)..1, (1 + x) ^ 2 * (1 - x) ^ 5 = 37 / 168

end

end awesome_exams.ma117.midterm.y2022_fall.p4
