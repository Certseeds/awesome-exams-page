module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 2-5 题（填空）

题面：设 $f(x)$ 在 $(0, \infty)$ 上连续，且 $\int_0^{x^2(1+x)} f(t)\,dt = x$，则 $f(2) = $ ______。

答案：$1/5$。

建模与核验：
- 记 $u(x) = x^2(1 + x)$，则 $u(1) = 2$，$u'(1) = 2 \cdot 1 + 3 \cdot 1^2 = 5$。
- 记 $F(x) = \int_0^{u(x)} f(t)\,dt$，对 $x > 0$ 有 $F(x) = x$，故 $F'(1) = 1$；
  由微积分基本定理与链式法则 $F'(1) = f(u(1)) u'(1) = 5 f(2)$，得 $f(2) = 1/5$。
- 【建模取舍】原题只写 `f` 在 `(0, ∞)` 连续，积分下限为 `0`。若把连续性升格为
  `ContinuousOn f (Set.Ici 0)`，前件对任何 `f` 恒假（空真）：由 0 处右连续存在
  `M, δ > 0` 使 `[0, δ]` 上 `|f| ≤ M`，取小 `x > 0` 使 `u(x) < δ` 且 `2 M x < 1`，
  则 `x = |∫₀^{u(x)} f| ≤ M · u(x) = M x²(1+x) < 2 M x² < x`，矛盾。
  故保持原题表述 `ContinuousOn f (Set.Ioi 0)`：此时前件非空（显式解在 `0` 附近
  `f(y) ~ 1/(2√y)`，为可积的弱奇点：令 `x(y)` 为 `x²(1+x) = y` 的唯一正根，
  取 `f(y) = 1/(2x(y)+3x(y)²)` 即可），且微积分基本定理只需在积分上限
  `u(x) = x²(1+x) > 0` 处使用（`f` 在 `u(x)` 连续）；区间可积性由等式右端 `x ≠ 0`
  自动强制（Lean 对不可积函数取积分为 `0`）。
-/

/-- 第 2-5 题：由 `∫_0^{x^2(1+x)} f = x`（`x > 0`）与 `f` 在 `(0, ∞)` 连续推出 `f 2 = 1/5`。 -/
abbrev p2_5_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioi (0 : ℝ)) →
    (∀ x : ℝ, 0 < x → (∫ t in (0 : ℝ)..(x ^ 2 * (1 + x)), f t) = x) → f 2 = 1 / 5

end

end awesome_exams.ma117.midterm.y2025_fall.p2_5
