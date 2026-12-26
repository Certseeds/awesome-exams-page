module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_2

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 2-2 题

题面：若直线 `y = 9x + b` 是曲线 `y = x³ - 3x` 的切线，则 `b = ?`

答案：`16` 或 `-16`。
建模要点：切点 `x₀` 须满足 `f'(x₀) = 3x₀² - 3 = 9`，即 `x₀ = ±2`；
切线过切点给出 `b = x₀³ - 3x₀ - 9x₀ = x₀³ - 12x₀`，
代入得 `b = -16`（`x₀ = 2`）或 `b = 16`（`x₀ = -2`）。
-/

/-- 第 2-2 题：`y = 9x + b` 为 `y = x³ - 3x` 的切线当且仅当 `b = 16` 或 `b = -16`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ b : ℝ,
    (∃ x0 : ℝ,
      HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x) 9 x0 ∧
      9 * x0 + b = x0 ^ 3 - 3 * x0) ↔
    (b = 16 ∨ b = -16)

end

end awesome_exams.ma117.midterm.y2022_fall.p2_2
