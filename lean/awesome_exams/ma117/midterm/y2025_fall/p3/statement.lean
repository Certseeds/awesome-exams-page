module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p3

@[expose] public section

/-!
# 2025 秋 MA117 期中 第三大题（求下列函数的一阶导数）

- 3-1：$y = \sin\sqrt{1 + \sqrt{x}}$。
  答案：$y' = \dfrac{\cos\sqrt{1 + \sqrt{x}}}{4\sqrt{x}\sqrt{1 + \sqrt{x}}}$（$x > 0$）。
- 3-2：$y = \dfrac{x^3 + 1}{1 - x^2}$。
  答案：$y' = -\dfrac{x(x - 2)}{(x - 1)^2}$（$x \ne \pm 1$）。

建模与核验：
- 3-1：链式法则，$x > 0$ 保证两层根号内均正。
- 3-2：商的求导法则并化简
  $f'(x) = \dfrac{3x^2(1 - x^2) + 2x(x^3 + 1)}{(1 - x^2)^2}
  = -\dfrac{x(x - 2)}{(x - 1)^2}$。
  在 $x = \pm 1$ 处：题面函数的分母为 $0$，定义域不含 $\pm 1$；Lean 中 `/` 约定
  `a / 0 = 0`，故 `f32 1 = 0`、`f32 (-1) = 0`。但 $x \to -1$ 时有理极限为 $3/2 \ne 0 = f32(-1)$，
  $x \to 1$ 时函数无界，故 `f32` 在 $1$ 与 $-1$ 处均不可导；命题一并记录这一点。
-/

/-- 第 3-1 题：`y = sin √(1 + √x)` 在 `x > 0` 处的导数为 `cos √(1 + √x) / (4 √x √(1 + √x))`。 -/
abbrev p3_1_stmt : Prop :=
  ∀ x : ℝ, 0 < x →
    HasDerivAt (fun x : ℝ => Real.sin (Real.sqrt (1 + Real.sqrt x)))
      (Real.cos (Real.sqrt (1 + Real.sqrt x)) /
        (4 * Real.sqrt x * Real.sqrt (1 + Real.sqrt x))) x

/-- 第 3-2 题给定的函数 `f(x) = (x^3 + 1) / (1 - x^2)`。 -/
noncomputable def f32 (x : ℝ) : ℝ :=
  (x ^ 3 + 1) / (1 - x ^ 2)

/-- 第 3-2 题：`f32` 在 `x ≠ ±1` 处的导数为 `-x(x - 2)/(x - 1)^2`，且在 `±1` 处不可导。 -/
abbrev p3_2_stmt : Prop :=
  (∀ x : ℝ, x ≠ 1 → x ≠ -1 → HasDerivAt f32 (-x * (x - 2) / (x - 1) ^ 2) x) ∧
    ¬ DifferentiableAt ℝ f32 1 ∧ ¬ DifferentiableAt ℝ f32 (-1)

end

end awesome_exams.ma117.midterm.y2025_fall.p3
