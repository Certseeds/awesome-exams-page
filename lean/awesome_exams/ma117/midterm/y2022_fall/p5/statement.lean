module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第五大题

题面：求 `f(x) = 2/(1 - x) + √(1 + x)` 在 `x = 0` 处的线性近似。

答案：线性近似为 `L(x) = f(0) + f'(0)(x - 0) = 3 + (5/2) x`。
建模要点：`f(0) = 2 + 1 = 3`；`f'(x) = 2/(1 - x)^2 + 1/(2√(1 + x))`，
故 `f'(0) = 2 + 1/2 = 5/2`。
【笔误说明】官方答案写作 `(3/2) x + 3`，斜率 `3/2` 系笔误，正确斜率应为 `5/2`；
本命题按正确答案 `5/2` 陈述。
-/

/-- 第 5 题中的函数 `f5(x) = 2/(1 - x) + √(1 + x)`。 -/
noncomputable def f5 (x : ℝ) : ℝ :=
  2 / (1 - x) + Real.sqrt (1 + x)

/-- 第五大题：`f5` 在 `0` 处的线性近似为 `3 + (5/2) x`，且 `f5'(0) = 5/2`。 -/
abbrev p5_stmt : Prop :=
  f5 0 = 3 ∧
  HasDerivAt f5 (5 / 2) 0 ∧
  (∀ x : ℝ, f5 0 + deriv f5 0 * (x - 0) = 3 + (5 / 2) * x)

end

end awesome_exams.ma117.midterm.y2022_fall.p5
