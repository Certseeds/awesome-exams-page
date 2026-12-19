module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p1

@[expose] public section

/-!
# MA102a 2022 春 期末 第 1 题（计算题 1-1～1-4）的给定对象

- 1-1：二元函数 $z(x,y)=xy+xf(y/x)$；
- 1-2：二元函数 $u(x,y)=xy^2e^{xy}$；
- 1-3：由方程组 $xu-yv=1,\ yu+xv=0$ 确定 $u,v$ 的隐式关系；
- 1-4：圆周 $x^2+y^2=a^2$ 在第一象限部分的参数化 $(a\cos t,a\sin t)$，
  $t\in[0,\pi/2]$，以及第一型曲线积分
  $$\int_L e^{\sqrt{x^2+y^2}}\,ds
  =\int_0^{\pi/2}e^{\sqrt{x(t)^2+y(t)^2}}
    \sqrt{(x'(t))^2+(y'(t))^2}\,dt.$$
-/

/-- 1-1 中的函数 $z(x,y)=xy+xf(y/x)$。 -/
noncomputable def z1 (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * y + x * f (y / x)

/-- 1-2 中的函数 $u(x,y)=xy^2e^{xy}$。 -/
noncomputable def u12 (x y : ℝ) : ℝ :=
  x * y ^ 2 * Real.exp (x * y)

/-- 1-3 中的第一个方程 $xu-yv=1$。 -/
def implEq1 (u v : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  x * u x y - y * v x y = 1

/-- 1-3 中的第二个方程 $yu+xv=0$。 -/
def implEq2 (u v : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  y * u x y + x * v x y = 0

/-- 1-4 中圆周在第一象限部分的参数化 $(a\cos t,a\sin t)$。 -/
noncomputable def circleArc (a t : ℝ) : ℝ × ℝ :=
  (a * Real.cos t, a * Real.sin t)

/-- 1-4 中第一型曲线积分的参数化定义：
$\int_0^{\pi/2}e^{\sqrt{x(t)^2+y(t)^2}}\sqrt{(x'(t))^2+(y'(t))^2}\,dt$。 -/
noncomputable def lineIntegral14 (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    Real.exp (Real.sqrt ((circleArc a t).1 ^ 2 + (circleArc a t).2 ^ 2)) *
      Real.sqrt
        ((deriv (fun s : ℝ => (circleArc a s).1) t) ^ 2 +
          (deriv (fun s : ℝ => (circleArc a s).2) t) ^ 2)

end

end awesome_exams.ma102a.final.y2022_spring.p1
