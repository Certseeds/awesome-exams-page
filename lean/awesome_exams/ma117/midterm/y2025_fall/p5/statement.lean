module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p5

@[expose] public section

/-!
# 2025 秋 MA117 期中 第五大题

题面：若 $\sin x + xy + y^2 = 1$，求 $\dfrac{d^2 y}{dx^2}$ 在点 $(0, 1)$ 处的值。

答案：$0$。

建模与核验：
- 由 $\sin x + x y + y^2 = 1$ 在 $0$ 的邻域内成立（题设 $x \in (-1, 1)$），
  在 $(0, 1)$ 处（$y(0) = 1$）求导：
  $\cos x + y + x y' + 2 y y' = 0$，代入 $x = 0, y = 1$ 得 $y'(0) = -1$。
- 再求导：$-\sin x + 2 y' + x y'' + 2 (y')^2 + 2 y y'' = 0$，
  代入得 $-2 + 2 + 2 y''(0) = 0$，即 $y''(0) = 0$。
- 前提 `y 0 = 1`、`DifferentiableAt ℝ y 0`、`DifferentiableAt ℝ (deriv y) 0`
  保证 `y` 与 `y'` 在 `0` 处可导。
- 证明提示：题设只在 `0` 处给了可导性；由恒等式在 `(-1, 1)` 上成立、`y` 在 `0` 连续且
  `y 0 = 1`，可在 `0` 的小邻域内用求根公式选出光滑分支
  $y(x) = \frac{-x + \sqrt{x^2 - 4(\sin x - 1)}}{2}$（另一根趋于 $-1$），
  从而 `y` 在 `0` 附近与光滑函数一致；也可对恒等式直接做两次 `HasDerivAt` 链式求导。
-/

/-- 第五大题：由隐式方程 `sin x + x*y + y² = 1` 与 `y 0 = 1` 推出 `y''(0) = 0`。 -/
abbrev p5_stmt : Prop :=
  ∀ (y : ℝ → ℝ), y 0 = 1 → DifferentiableAt ℝ y 0 →
    DifferentiableAt ℝ (deriv y) 0 →
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, Real.sin x + x * y x + (y x) ^ 2 = 1) →
    deriv (deriv y) 0 = 0

end

end awesome_exams.ma117.midterm.y2025_fall.p5
