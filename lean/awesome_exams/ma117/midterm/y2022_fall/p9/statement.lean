module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p9

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第九大题

题面：设 `f` 在 `(-∞, ∞)` 上连续，定义
`F(x) = ∫₀^x x t f(x² - t²) dt`，求 `F'(x)`。

答案：`F'(x) = (1/2) ∫₀^{x²} f(u) du + x² f(x²)`。
建模要点：题面被积函数 `xt` 按 `x * t` 理解。令 `u = x² - t²`（`du = -2t dt`），
对任意 `x`（含 `x < 0`，此时积分方向反转两次相消）有
`F(x) = (x/2) ∫₀^{x²} f(u) du`。
对 `x` 求导：`F'(x) = (1/2) ∫₀^{x²} f(u) du + (x/2) * f(x²) * 2x`
`= (1/2) ∫₀^{x²} f(u) du + x² f(x²)`。
命题以 `HasDerivAt (F9 f) ... x` 陈述（比 `deriv` 等式更强，且对所有实数 `x` 成立）。
-/

/-- 第 9 题中的函数 `F9 f x = ∫₀^x x * t * f(x² - t²) dt`。 -/
noncomputable def F9 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, x * t * f (x ^ 2 - t ^ 2)

/-- 第九大题：`F9 f` 在 `x` 处的导数为 `(1/2) ∫₀^{x²} f + x² f(x²)`。 -/
abbrev p9_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), Continuous f →
    HasDerivAt (F9 f)
      ((1 / 2) * (∫ u in (0 : ℝ)..(x ^ 2), f u) + x ^ 2 * f (x ^ 2)) x

end

end awesome_exams.ma117.midterm.y2022_fall.p9
