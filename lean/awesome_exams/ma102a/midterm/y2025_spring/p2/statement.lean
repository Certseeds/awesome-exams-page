module

public import awesome_exams.ma102a.midterm.y2025_spring.p2.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p2

open MeasureTheory

@[expose] public section

/-!
# MA102a 2025 春 期中 第二大题：命题陈述

题面：曲线 $l: y=1-|x|^{3/2}$（$-1\le x\le 1$）。
2-1 求 $l$ 的弧长；2-2 求 $l$ 绕 $x$ 轴旋转一周所得的旋转体的体积。

参考结果（主代理已用 SymPy 验证）：
1. 弧长 $L = \frac{2}{27}(13\sqrt{13}-8) = \frac{26\sqrt{13}-16}{27}$。
   命题中采用导数弧长积分形式 $\int_{-1}^{1}\sqrt{1+(y'(x))^2}\,dx$。
   证明提示：
   - 可证 `∀ x : ℝ, (deriv curveY x) ^ 2 = (9 / 4) * |x|`：分 `x > 0`（导数
     `-(3/2) * Real.sqrt x`）、`x < 0`（导数 `+(3/2) * Real.sqrt (-x)`）、`x = 0`
     （`|x|` 虽在 0 不可导，但 `|x|^(3/2)` 在 0 处导数为 `0`，差商为 `±|x|^(1/2) → 0`）。
   - 利用对称性或区间可加性拆成 `2 * ∫ x in (0:ℝ)..1, Real.sqrt (1 + (9/4)*x)`。
   - 原函数取 `F(x) = (8 / 27) * (Real.sqrt (1 + (9 / 4) * x)) ^ 3`：令
     `s = Real.sqrt (1 + (9/4)*x)`，则 `s' = (9/8) / s`（`s > 0`），
     `(s^3)' = 3 * s^2 * s' = (27/8) * s`，故 `((8/27) * s^3)' = s`。
     端点差 `F(1) - F(0)` 中 `s(1) = sqrt(13/4) = sqrt(13)/2`，立方得 `13*sqrt(13)/8`，
     乘 `8/27` 再乘区间因子 `2` 即得 `2*(13*sqrt(13) - 8)/27`。
2. 体积 $V = \pi\int_{-1}^{1} y(x)^2\,dx
   = 2\pi\int_{0}^{1}(1-x^{3/2})^2\,dx = \frac{9\pi}{10}$。
   体积等式右端为 `ENNReal.ofReal (9 * Real.pi / 10)`（纯数值，不带参数量词）。
-/

/-- 2-1 弧长命题：曲线 $y=1-|x|^{3/2}$ 在 $[-1,1]$ 上的弧长为 $\frac{2}{27}(13\sqrt{13}-8)$。 -/
abbrev p2_1_stmt : Prop :=
  ∫ x in (-1 : ℝ)..1, Real.sqrt (1 + (deriv curveY x) ^ 2) =
    2 * (13 * Real.sqrt 13 - 8) / 27

/-- 2-2 体积命题：旋转体三维 Lebesgue 体积为 $\frac{9\pi}{10}$。 -/
abbrev p2_2_stmt : Prop :=
  MeasureTheory.volume revolveBody = ENNReal.ofReal (9 * Real.pi / 10)

/-- 第二大题总命题：弧长与旋转体体积命题的合取。 -/
abbrev p2_stmt : Prop :=
  p2_1_stmt ∧ p2_2_stmt

end

end awesome_exams.ma102a.midterm.y2025_spring.p2
