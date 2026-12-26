module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_4

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 1-4 题

题面：设 `f(x) = x^2 sin(1/x)`（`x ≠ 0`），`f(0) = 0`。下列哪项正确？
(A) `f''(0) = 0` 且 `(0, 0)` 是拐点；
(B) `f''(0) = 0` 且 `(0, 0)` 不是拐点；
(C) `f''(0)` 不存在且 `(0, 0)` 是拐点；
(D) `f''(0)` 不存在且 `(0, 0)` 不是拐点。

答案：(D)。

建模要点：
- 分段用 `if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)` 定义（显式给出 `f14 0 = 0`；
  不能依赖 Lean 的 `1 / 0 = 0` 约定）。
- `f'(0) = 0`，`x ≠ 0` 时 `f'(x) = 2 x sin(1/x) - cos(1/x)`，
  `f''(x) = (2 x^2 sin(1/x) - 2 x cos(1/x) - sin(1/x)) / x^2`；
  差商 `(f'(h) - f'(0)) / h = 2 sin(1/h) - cos(1/h) / h` 无极限，
  故 `¬ DifferentiableAt ℝ (deriv f14) 0`（排除 A、B）。
- 在 `x = ±1/(nπ)` 处 `f''` 交替取 `±2π n` 型值，符号在 `0` 两侧任意小邻域内无限交替，
  故任一侧都没有固定凹凸性；按“拐点要求两侧邻域内凹凸性确定且改变”的标准定义，
  `(0, 0)` 不是拐点（排除 C，选 D）。
  形式化为：任意 `ε > 0`，在 `(0, ε)` 与 `(-ε, 0)` 内均有二阶导为正的点与为负的点。
-/

/-- 第 1-4 题中的函数 `f14(x) = x^2 sin(1/x)`（`x ≠ 0`），`f14(0) = 0`。 -/
noncomputable def f14 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

/-- 第 1-4 题：`f14''(0)` 不存在，且 `(0, 0)` 不是拐点。 -/
abbrev p1_4_stmt : Prop :=
  ¬ DifferentiableAt ℝ (deriv f14) (0 : ℝ) ∧
  ∀ ε : ℝ, 0 < ε →
    (∃ x ∈ Set.Ioo (0 : ℝ) ε, 0 < deriv (deriv f14) x) ∧
    (∃ x ∈ Set.Ioo (0 : ℝ) ε, deriv (deriv f14) x < 0) ∧
    (∃ x ∈ Set.Ioo (-ε) (0 : ℝ), 0 < deriv (deriv f14) x) ∧
    (∃ x ∈ Set.Ioo (-ε) (0 : ℝ), deriv (deriv f14) x < 0)

end

end awesome_exams.ma117.midterm.y2024_fall.p1_4
