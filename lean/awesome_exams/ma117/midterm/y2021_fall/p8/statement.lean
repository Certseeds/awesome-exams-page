module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p8

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第八大题

题面：求曲线 `y = 1 + x + ∫_0^x cos((x - t)²) dt` 在点 `(0, 1)` 处的切线方程。

答案：切线方程为 `y = 2x + 1`（即 `F 0 = 1` 且 `deriv F 0 = 2`）。
建模要点：被积函数含参变量 `x`，先做换元 `u = x - t`（`t : 0 → x` 对应 `u : x → 0`）
将积分化为 `∫ u in (0:ℝ)..x, Real.cos (u ^ 2)`，再对变上限积分求导得被积函数
`cos (x²)`，在 `x = 0` 处值为 `1`，加上外层的 `1` 即 `deriv F 0 = 2`。
由 `F 0 = 1` 与 `deriv F 0 = 2` 即得切线方程 `y - 1 = 2 * (x - 0)`，亦即 `y = 2x + 1`。
-/

/-- 第八大题：曲线在 `(0, 1)` 处的函数值、导数值（切线 `y = 2x + 1`）。 -/
abbrev p8_stmt : Prop :=
  let F : ℝ → ℝ := fun x => 1 + x + ∫ t in (0 : ℝ)..x, Real.cos ((x - t) ^ 2)
  F 0 = 1 ∧ deriv F 0 = 2

end

end awesome_exams.ma117.midterm.y2021_fall.p8
