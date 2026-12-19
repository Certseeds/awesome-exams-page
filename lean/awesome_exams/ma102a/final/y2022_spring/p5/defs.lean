module

public import Mathlib.Analysis.Complex.Norm

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p5

@[expose] public section

/-!
# MA102a 2022 春 期末 第 5 题的积分区域与函数

原题面：设 $f(x,y)$ 是 $D=\{(x,y):x^2+y^2\le r^2\}$ 上的非负连续函数，
$A=\sqrt{a^2+b^2}>r$，证明
$$\frac{m}{A+r}\pi r^2
 \le\iint_D\frac{f(x,y)}{\sqrt{(x-a)^2+(y-b)^2}}\,dx\,dy
 \le\frac{M}{A-r}\pi r^2,$$
其中 $M=\max_D f$，$m=\min_D f$。

这里用复平面 $\mathbb C$ 表示 $\mathbb R^2$（$z=x+yi$），
于是 $x^2+y^2=|z|^2$，$\sqrt{(x-a)^2+(y-b)^2}=|z-(a+bi)|$。
-/

/-- 闭圆盘 $D=\{z\in\mathbb C:|z|^2\le r^2\}$。 -/
def disk5 (r : ℝ) : Set ℂ :=
  {z : ℂ | z.re ^ 2 + z.im ^ 2 ≤ r ^ 2}

/-- 点 $(a,b)$ 对应的复数 $a+bi$。 -/
def pt5 (a b : ℝ) : ℂ :=
  (a : ℂ) + (b : ℂ) * Complex.I

/-- 原题中的常数 $A=\sqrt{a^2+b^2}$。 -/
noncomputable def A5 (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2)

/-- $f$ 在闭圆盘上的最大值（即 `sSup`；在题设条件下由紧性可取到）。 -/
noncomputable def max5 (f : ℂ → ℝ) (r : ℝ) : ℝ :=
  sSup (f '' disk5 r)

/-- $f$ 在闭圆盘上的最小值（即 `sInf`；在题设条件下由紧性可取到）。 -/
noncomputable def min5 (f : ℂ → ℝ) (r : ℝ) : ℝ :=
  sInf (f '' disk5 r)

/-- 第 5 题被积函数 $f(x,y)/\sqrt{(x-a)^2+(y-b)^2}$。 -/
noncomputable def integrand5 (f : ℂ → ℝ) (a b : ℝ) (z : ℂ) : ℝ :=
  f z / ‖z - pt5 a b‖

end

end awesome_exams.ma102a.final.y2022_spring.p5
