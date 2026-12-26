module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期中 第五大题：给定对象与建模

原题面：计算由平面曲线 $\frac{x^{2}}{a^{2}}-\frac{y^{2}}{b^{2}}=1$
位于 $a \leq x \leq 2 a$ 弧段绕 $x$ 轴旋转一周所形成的旋转体体积与旋转面面积。
提示：$\int \sqrt{x^{2}-a^{2}} dx = \frac{x}{2}\sqrt{x^{2}-a^{2}}
- \frac{a^{2}}{2}\ln(x+\sqrt{x^{2}-a^{2}}) + C$。

建模说明（默认参数 $a > 0,\ b > 0$）：
- 母线取双曲线右支上半部分 $y = \frac{b}{a}\sqrt{x^2-a^2}$，即 `f a b x`。
- 平面区域 `region5 a b` 为曲线下方、$x$ 轴上方、$x \in [a, 2a]$ 之间的区域。
- 旋转体 `revolveX (region5 a b)` 为空间点 $(x, u, v)$ 满足
  $(x, \sqrt{u^2+v^2}) \in \text{region5}$ 的三维集合；因截面半径 $f\,a\,b\,x \ge 0$，
  截面即圆心在原点、半径为 $f\,a\,b\,x$ 的圆盘，可用 Fubini 截面法求三维 Lebesgue 体积。
- 旋转面面积（侧面积，第一型曲面积分）：在 $(a, 2a]$ 内由 $y' = \frac{b x}{a\sqrt{x^2-a^2}}$，
  $2\pi y\sqrt{1+y'^2} = \frac{2\pi b}{a^2}\sqrt{(a^2+b^2)x^2-a^4}$。
  被积函数在 $(a, 2a)$ 内逐点相等，端点单点不影响定积分值，故面积积分严格等于 `surfAreaInt`。
- `surfPrim a b` 是化简后根式因子 $\sqrt{(a^2+b^2)x^2-a^4}$ 的原函数（不含 $2\pi b/a^2$ 因子），
  完整面积原函数需再乘常数因子 $\frac{2\pi b}{a^2}$。
-/

/-- 旋转母线（双曲线右支上半支）：$f(x) = \frac{b}{a}\sqrt{x^2-a^2}$。 -/
noncomputable def f (a b x : ℝ) : ℝ :=
  (b / a) * Real.sqrt (x ^ 2 - a ^ 2)

/-- 母线下方的二维平面区域 $\{(x,y)\mid a\le x\le 2a,\ 0\le y\le f(x)\}$。 -/
noncomputable def region5 (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ 2 * a ∧ 0 ≤ p.2 ∧ p.2 ≤ f a b p.1}

/-- 二维平面点集 $D$ 绕 $x$ 轴旋转一周所得三维点集。 -/
noncomputable def revolveX (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p : ℝ × (ℝ × ℝ) | (p.1, Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)) ∈ D}

/-- 旋转面面积积分（已约去 $\sqrt{x^2-a^2}$ 的化简被积函数在 $[a,2a]$ 上的定积分）。 -/
noncomputable def surfAreaInt (a b : ℝ) : ℝ :=
  ∫ x in a..(2 * a),
    (2 * Real.pi * b / a ^ 2) * Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4)

/-- 根式因子 $\sqrt{(a^2+b^2)x^2-a^4}$ 的原函数 $F(x)$（令 $k=\sqrt{a^2+b^2}$）：
$F(x)=\frac{x}{2}\sqrt{k^2x^2-a^4}-\frac{a^4}{2k}\ln(kx+\sqrt{k^2x^2-a^4})$。 -/
noncomputable def surfPrim (a b x : ℝ) : ℝ :=
  (x / 2) * Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4) -
    (a ^ 4 / (2 * Real.sqrt (a ^ 2 + b ^ 2))) *
      Real.log (Real.sqrt (a ^ 2 + b ^ 2) * x +
        Real.sqrt ((a ^ 2 + b ^ 2) * x ^ 2 - a ^ 4))

end

end awesome_exams.ma102a.midterm.y2024_spring.p5
