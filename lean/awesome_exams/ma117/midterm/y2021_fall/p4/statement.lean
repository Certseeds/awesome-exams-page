module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第四大题

题面：已知曲线方程为 `y^3 + y = 2 cos x`，求 `dy/dx|_{x=0}` 和 `d²y/dx²|_{x=0}`。

答案：`y'(0) = 0`，`y''(0) = -1/2`。
建模要点：直接给定 `y 0 = 1`（满足 `1^3 + 1 = 2 = 2 cos 0`；也可由 `t^3 + t` 严格单调
从方程推出唯一实解 `y 0 = 1`）。对隐式方程在 `(-1, 1)` 上求两次导：
`3 y² y' + y' = -2 sin x` 得 `y'(0) = 0`；再求导得
`(3 y² + 1) y'' + 6 y (y')² = -2 cos x`，代入得 `4 y''(0) = -2`。
-/

/-- 第四大题：隐函数 `y^3 + y = 2 cos x` 在 `x = 0` 处的一、二阶导数值。 -/
abbrev p4_stmt : Prop :=
  ∀ y : ℝ → ℝ, y 0 = 1 →
    DifferentiableAt ℝ y 0 →
    DifferentiableAt ℝ (deriv y) 0 →
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, y x ^ 3 + y x = 2 * Real.cos x) →
    deriv y 0 = 0 ∧ deriv (deriv y) 0 = -1 / 2

end

end awesome_exams.ma117.midterm.y2021_fall.p4
