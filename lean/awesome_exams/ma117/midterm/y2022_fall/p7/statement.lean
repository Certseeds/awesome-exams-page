module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p7

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第七大题

题面：设 `f(x) = x³ / (2(x - 1)²)`。
- 7-1：指出可能存在的拐点与局部极大、极小值点；
- 7-2：指出可能存在的水平、垂直与斜渐近线；
- 7-3：画出函数图像（作图题，不形式化）。

建模与答案要点：
- `f'(x) = x²(x - 3)/(2(x - 1)³)`，`f''(x) = 3x/(x - 1)^4`（`x ≠ 1`）。
- `x = 3` 为局部极小点，`f(3) = 27/8`；无局部极大点（`x = 1` 处按 Lean 全函数约定
  `f7 1 = 0`，但 `x → 1` 时 `f7 x → +∞`，故 `x = 1` 不是局部极大点）。
- `x = 0` 为驻点（`f'(0) = 0`），但 `f'` 在 `0` 两侧均为正，故不是极值点；
  `f''` 在 `x < 0` 为负、`x > 0`（`x ≠ 1`）为正，故 `(0, 0)` 为拐点。
  【建模修正】`deriv (deriv f7) 1 = 0`（`f7` 在 `1` 处不可导导致 `deriv f7 1 = 0`），
  因此 `0 < deriv (deriv f7) x` 仅在 `x > 0, x ≠ 1` 上断言，需显式排除 `x = 1`。
- 垂直渐近线 `x = 1`（两侧均趋于 `+∞`）；
- 无水平渐近线（`x → +∞` 趋于 `+∞`，`x → -∞` 趋于 `-∞`）；
- 斜渐近线 `y = x/2 + 1`（由 `f7 x = (x/2 + 1) + (3x - 2)/(2(x - 1)²)`，余项在 `±∞` 均趋于 `0`）。
- 7-3 为作图题，本文件不作形式化陈述。
-/

/-- 第 7 题中的函数 `f7(x) = x³ / (2(x - 1)²)`（`x = 1` 处按 Lean 约定取 `0`）。 -/
noncomputable def f7 (x : ℝ) : ℝ :=
  x ^ 3 / (2 * (x - 1) ^ 2)

/-- 第 7-1 题：局部极小点、无局部极大点、驻点与拐点（凹凸性）。 -/
abbrev p7_1_stmt : Prop :=
  IsLocalMin f7 3 ∧ f7 3 = 27 / 8 ∧
  (¬ ∃ x : ℝ, IsLocalMax f7 x) ∧
  deriv f7 0 = 0 ∧
  (∀ x ∈ Set.Iio (0 : ℝ), deriv (deriv f7) x < 0) ∧
  (∀ x ∈ Set.Ioi (0 : ℝ), x ≠ 1 → 0 < deriv (deriv f7) x)

/-- 第 7-2 题：垂直渐近线 `x = 1`，无水平渐近线，斜渐近线 `y = x/2 + 1`。 -/
abbrev p7_2_stmt : Prop :=
  Filter.Tendsto f7 (𝓝[>] (1 : ℝ)) Filter.atTop ∧
  Filter.Tendsto f7 (𝓝[<] (1 : ℝ)) Filter.atTop ∧
  (¬ ∃ L : ℝ, Filter.Tendsto f7 Filter.atTop (𝓝 L)) ∧
  (¬ ∃ L : ℝ, Filter.Tendsto f7 Filter.atBot (𝓝 L)) ∧
  Filter.Tendsto (fun x : ℝ => f7 x - (x / 2 + 1)) Filter.atTop (𝓝 0) ∧
  Filter.Tendsto (fun x : ℝ => f7 x - (x / 2 + 1)) Filter.atBot (𝓝 0)

end

end awesome_exams.ma117.midterm.y2022_fall.p7
