module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_3

open Filter Topology

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 2-3 题（填空）

题面：函数 $f(x) = \frac{x^2 - 1}{x} + x \sin\frac{1}{x}$ 图形的渐近线是 ______。

答案：垂直渐近线 $x = 0$ 与斜渐近线 $y = x + 1$（无水平渐近线）。

建模与核验：
- $f(x) = x - \frac{1}{x} + x \sin\frac{1}{x}$。
- 当 $x \to 0^-$ 时 $-1/x \to +\infty$，故 $f(x) \to +\infty$；
  当 $x \to 0^+$ 时 $-1/x \to -\infty$，故 $f(x) \to -\infty$。
  即 $x = 0$ 为垂直渐近线（左侧趋于 $+\infty$、右侧趋于 $-\infty$）。
- 当 $x \to \pm\infty$ 时 $x \sin(1/x) = \frac{\sin(1/x)}{1/x} \to 1$，
  故 $f(x) - (x + 1) = -\frac{1}{x} + x\sin(1/x) - 1 \to 0$，
  即 $y = x + 1$ 为斜渐近线（两端同一条）。
- 当 $x \to \pm\infty$ 时 $f(x) - (x + 1) \to 0$ 而 $x + 1$ 无界，故 $f$ 无有限极限，
  从而无水平渐近线。
-/

/-- 第 2-3 题给定的函数 `f(x) = (x^2 - 1)/x + x * sin(1/x)`。 -/
noncomputable def f23 (x : ℝ) : ℝ :=
  (x ^ 2 - 1) / x + x * Real.sin (1 / x)

/-- 第 2-3 题：垂直渐近线 `x = 0`（左 `+∞`、右 `-∞`），斜渐近线 `y = x + 1`（两端），无水平渐近线。 -/
abbrev p2_3_stmt : Prop :=
  (Tendsto f23 (𝓝[<] (0 : ℝ)) atTop ∧
    Tendsto f23 (𝓝[>] (0 : ℝ)) atBot ∧
    Tendsto (fun x : ℝ => f23 x - (x + 1)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => f23 x - (x + 1)) atBot (𝓝 0) ∧
    ¬ (∃ L : ℝ, Tendsto f23 atTop (𝓝 L)) ∧
    ¬ (∃ L : ℝ, Tendsto f23 atBot (𝓝 L)))

end

end awesome_exams.ma117.midterm.y2025_fall.p2_3
