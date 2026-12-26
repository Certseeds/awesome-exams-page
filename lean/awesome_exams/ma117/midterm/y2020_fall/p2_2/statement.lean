module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p2_2

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 2-2 题

题面：若 `f` 连续且 `∫₀^{x³-1} f(t) dt = x`，求 `f(7)`。

答案：`1/12`。对等式两边关于 `x` 求导得 `f(x³ - 1) * 3x² = 1`，取 `x = 2` 得 `f(7) * 12 = 1`。

【建模说明】原题面右端写作 `= x`，但取 `x = 1` 时左端 `∫₀⁰ f = 0 ≠ 1`，
前件对任何 `f` 恒假（空真）。即使仅改右端为 `= x - 1`，取 `x = 0` 处
（`u = x³ - 1 = -1` 且 `u' = 3x² = 0`）对 `F(x³-1) = x - 1` 求导也得 `0 = 1`，
前件仍恒假。故按题意最小修复为：右端改 `= x - 1` 且限制 `x ≥ 1`
（即积分上限 `u = x³ - 1 ≥ 0`）。此时显式解 `f(u) = (1/3)(u+1)^{-2/3}`（`u ≥ 0`，
可连续延拓到 `u < 0` 取常数 `1/3`），`F(u) = (u+1)^{1/3} - 1` 满足全部前提，
且 `f(7) = (1/3) · 8^{-2/3} = 1/12`，与官方答案一致（命题非空真）。
-/

/-- 第 2-2 题：由积分方程推出 `f 7 = 1/12`（右端按题意修正为 `x - 1` 并限 `x ≥ 1`）。 -/
abbrev p2_2_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    Continuous f →
      (∀ x : ℝ, 1 ≤ x → (∫ t in (0 : ℝ)..(x ^ 3 - 1), f t) = x - 1) →
      f 7 = 1 / 12

end

end awesome_exams.ma117.midterm.y2020_fall.p2_2
