module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p5

open Filter Topology

@[expose] public section

/-!
# 2024 秋 MA117 期中 第五大题

题面：判断下列极限是否存在；若存在求其值（不准使用 L'Hôpital 法则）：
- 5-1：`lim_{x → 1} (x^4 - 1) / (√(3 + x) - 2)`；
- 5-2：`lim_{x → -∞} x^2 sin(1/(2x)) / √(x^2 + 2024 x + 1)`。

答案：
- 5-1：`16`。分子 `x^4 - 1 = (x - 1)(x + 1)(x^2 + 1)`，
  分母 `√(3 + x) - 2 = (x - 1) / (√(3 + x) + 2)`，约去 `x - 1` 后极限为
  `(1 + 1)(1 + 1) / (1/4) = 16`。使用去心邻域 `𝓝[≠] 1` 排除 `x = 1` 处的 `0/0`。
- 5-2：`-1/2`。令 `u = 1/(2x) → 0`，
  `x^2 sin(1/(2x)) = (x/2) · (sin u / u)`；
  当 `x < 0` 时 `√(x^2 + 2024 x + 1) = -x √(1 + 2024/x + 1/x^2)`，
  于是原式 `= -1/2 · (sin u / u) / √(1 + 2024/x + 1/x^2) → -1/2`。
  极限方向取 `Filter.atBot`（`x → -∞`）。
-/

/-- 第 5-1 题：`(x^4 - 1) / (√(3 + x) - 2) → 16`（`x → 1`）。 -/
abbrev p5_1_stmt : Prop :=
  Filter.Tendsto
    (fun x : ℝ => (x ^ 4 - 1) / (Real.sqrt (3 + x) - 2))
    (𝓝[≠] (1 : ℝ)) (𝓝 (16 : ℝ))

/-- 第 5-2 题：`x^2 sin(1/(2x)) / √(x^2 + 2024 x + 1) → -1/2`（`x → -∞`）。 -/
abbrev p5_2_stmt : Prop :=
  Filter.Tendsto
    (fun x : ℝ =>
      (x ^ 2 * Real.sin (1 / (2 * x))) / Real.sqrt (x ^ 2 + 2024 * x + 1))
    Filter.atBot (𝓝 (-(1 : ℝ) / 2))

end

end awesome_exams.ma117.midterm.y2024_fall.p5
