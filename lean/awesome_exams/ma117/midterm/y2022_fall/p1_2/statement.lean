module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_2

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 1-2 题

题面：下列函数中哪一个是（在 `x → +∞` 时）有斜渐近线的？
选项：
(A) `√(2 x^3 + x + 1) / (x + 1)`；
(B) `(x^4 + 1) / (x^3 + sin x)`；
(C) `x + sin x`；
(D) `x + 1 / (2 + sin x)`。

正确选项为 (B)，斜渐近线为 `y = x`。
建模要点：
- 正向断言 (B)：`(x^4 + 1)/(x^3 + sin x) - x → 0`（`x → +∞`），即 `y = x` 为斜渐近线；
- 反向排除 (C) 与 (D)：都不存在 `k, b` 使函数与 `k x + b` 之差趋于 `0`
  （`sin x` 与 `1/(2 + sin x)` 振荡，除以 `x` 后仍无常数极限）。
- 选项 (A) 也仅有 `f(x)/x → 0` 且无界，故无斜渐近线（也无水平渐近线）；
  为保持命题紧凑，仅在此注释说明，未写入断言。
- 所有极限按 `Filter.atTop`（`x → +∞`）陈述。
-/

/-- 第 1-2 题：(B) 有斜渐近线 `y = x`，而 (C)、(D) 无斜渐近线。 -/
abbrev p1_2_stmt : Prop :=
  Filter.Tendsto
      (fun x : ℝ => (x ^ 4 + 1) / (x ^ 3 + Real.sin x) - x)
      Filter.atTop (𝓝 0) ∧
  (¬ ∃ k b : ℝ,
    Filter.Tendsto (fun x : ℝ => (x + Real.sin x) - (k * x + b))
      Filter.atTop (𝓝 0)) ∧
  (¬ ∃ k b : ℝ,
    Filter.Tendsto (fun x : ℝ => (x + (2 + Real.sin x)⁻¹) - (k * x + b))
      Filter.atTop (𝓝 0))

end

end awesome_exams.ma117.midterm.y2022_fall.p1_2
