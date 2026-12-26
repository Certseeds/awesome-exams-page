module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p8

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第八大题

题面：设 `y = f(x)` 是由方程 `2y³ - y² + 3xy - 2x² - 2 = 0` 确定的隐函数，
求曲线 `y = f(x)` 在 `x = 1` 处的切线方程。

答案：切线方程为 `y = (1/7)(x - 1) + 1 = x/7 + 6/7`（即 `x - 7y + 6 = 0`）。
建模要点：曲线在 `x = 1` 处过点 `(1, 1)`（也可由方程
`2y³ - y² + 3y - 4 = (y - 1)(2y² + y + 4) = 0` 及 `2y² + y + 4` 无实根推出）。
对隐式方程求导：`(6y² - 2y + 3x) y' + 3y - 4x = 0`，
代入 `(1, 1)` 得 `7 y' - 1 = 0`，故 `y' = 1/7`，切线斜率为 `1/7`。
命题取 `y' = 1/7`（切线由点 `(1, y 1) = (1, 1)` 与斜率 `y'` 唯一确定，
其方程在注释中给出）。
-/

/-- 第八大题：隐函数在 `x = 1` 处的导数为 `1/7`（切线 `y = x/7 + 6/7`）。 -/
abbrev p8_stmt : Prop :=
  ∀ (y : ℝ → ℝ) (y' : ℝ),
    y 1 = 1 →
    HasDerivAt y y' 1 →
    (∀ x ∈ Set.Ioo (0 : ℝ) 2,
      2 * (y x) ^ 3 - (y x) ^ 2 + 3 * x * (y x) - 2 * x ^ 2 - 2 = 0) →
    y' = 1 / 7

end

end awesome_exams.ma117.midterm.y2022_fall.p8
