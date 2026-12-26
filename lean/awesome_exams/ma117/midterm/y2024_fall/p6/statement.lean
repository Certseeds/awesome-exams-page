module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p6

@[expose] public section

/-!
# 2024 秋 MA117 期中 第六大题

题面：设 `f(x) = x^{2/3} (6 - x)^{1/3}`。
- 6-1：求 `f` 的局部极值点及局部极值；
- 6-2：求图像向上凹与向下凹的开区间；
- 6-3：画出函数图像（作图题，不形式化）。

答案与计算：
- `x ≠ 0, 6` 时 `f'(x) = (4 - x) / (∛x · (∛(6 - x))^2)`；
  `f' < 0` 于 `(-∞, 0)`，`f' > 0` 于 `(0, 4)`，`f' < 0` 于 `(4, ∞)`。
  故 `x = 0` 为局部极小点，极小值 `f(0) = 0`；
  `x = 4` 为局部极大点，极大值 `f(4) = 2 ∛4 = 2^{5/3}`。
- 二阶导：`x ≠ 0, 6` 时
  - `0 < x < 6`：`f''(x) = -8 / (x^{4/3} (6 - x)^{5/3}) < 0`；
  - `x < 0`：`f''(x) = -8 / ((-x)^{4/3} (6 - x)^{5/3}) < 0`；
  - `x > 6`：`f''(x) = 8 / (x^{4/3} (x - 6)^{5/3}) > 0`。
  故在 `(-∞, 0)` 与 `(0, 6)` 上严格凹（向下凹），在 `(6, ∞)` 上严格凸（向上凹）；
  `(6, 0)` 为拐点。
- 6-3 为作图题，本文件不作形式化陈述。

建模要点：
- Mathlib 中无 `Real.cbrt`，且 `Real.rpow` 对负底数不表示实立方根，
  故自建实数立方根 `cbrtR`：`t ≥ 0` 取 `t^{1/3}`，`t < 0` 取 `-(-t)^{1/3}`。
  于是 `x^{2/3}` 实现为 `(cbrtR x)^2`（对负 `x` 也是实数平方），
  函数记为 `f6 x = (cbrtR x)^2 * cbrtR (6 - x)`。
- “向上凹 / 向下凹”分别用 `StrictConvexOn` / `StrictConcaveOn` 刻画，
  与二阶导在对应开区间严格定号完全对应。
-/

/-- 实数立方根 `∛t`：`t ≥ 0` 时为 `t^(1/3)`，`t < 0` 时为 `-(-t)^(1/3)`。
（Mathlib 中无 `Real.cbrt`，且 `Real.rpow` 负底数不表示实立方根。） -/
noncomputable def cbrtR (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ ((1 : ℝ) / 3) else -((-t) ^ ((1 : ℝ) / 3))

/-- 第 6 题函数 `f6(x) = x^{2/3} (6 - x)^{1/3}` 的实数版本。 -/
noncomputable def f6 (x : ℝ) : ℝ :=
  (cbrtR x) ^ 2 * cbrtR (6 - x)

/-- 第 6-1 题：`x = 0` 为局部极小点（值 `0`），`x = 4` 为局部极大点（值 `2 ∛4`）。 -/
abbrev p6_1_stmt : Prop :=
  IsLocalMin f6 0 ∧ f6 0 = 0 ∧
  IsLocalMax f6 4 ∧ f6 4 = 2 * cbrtR 4

/-- 第 6-2 题：`f6` 在 `(6, ∞)` 严格凸（向上凹），
在 `(-∞, 0)` 与 `(0, 6)` 严格凹（向下凹）。 -/
abbrev p6_2_stmt : Prop :=
  StrictConvexOn ℝ (Set.Ioi (6 : ℝ)) f6 ∧
  StrictConcaveOn ℝ (Set.Iio (0 : ℝ)) f6 ∧
  StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 6) f6

end

end awesome_exams.ma117.midterm.y2024_fall.p6
