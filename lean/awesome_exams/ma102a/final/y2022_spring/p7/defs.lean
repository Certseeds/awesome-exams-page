module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p7

@[expose] public section

/-!
# MA102a 2022 春 期末 第 7 题的曲线与曲线积分

原题面：计算曲线积分
$$\int_\Gamma\frac{y\,dx-x\,dy}{x^2+y^2},$$
其中 $\Gamma$ 为平面上的闭曲线
$$x^2+4y^2-2\sqrt3\,x-1=0,$$
方向为逆时针方向。

曲线可写为椭圆 $\frac{(x-\sqrt3)^2}{4}+y^2=1$，其逆时针参数化为
$$\gamma(\theta)=(\sqrt3+2\cos\theta,\ \sin\theta),\qquad 0\le\theta\le2\pi.$$
-/

/-- 第 7 题的椭圆曲线点集 $x^2+4y^2-2\sqrt3 x-1=0$。 -/
def ellipse7 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + 4 * p.2 ^ 2 - 2 * Real.sqrt 3 * p.1 - 1 = 0}

/-- 第 7 题曲线 $\Gamma$ 的逆时针参数化
$\gamma(\theta)=(\sqrt3+2\cos\theta,\sin\theta)$。 -/
noncomputable def ellipseCurve7 (θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt 3 + 2 * Real.cos θ, Real.sin θ)

/-- 第 7 题的曲线积分
$$\int_\Gamma\frac{y\,dx-x\,dy}{x^2+y^2}
 =\int_0^{2\pi}\frac{y(\theta)x'(\theta)-x(\theta)y'(\theta)}
 {x(\theta)^2+y(\theta)^2}\,d\theta.$$ -/
noncomputable def lineIntegral7 : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((ellipseCurve7 θ).2 * deriv (fun s : ℝ => (ellipseCurve7 s).1) θ -
        (ellipseCurve7 θ).1 * deriv (fun s : ℝ => (ellipseCurve7 s).2) θ) /
      ((ellipseCurve7 θ).1 ^ 2 + (ellipseCurve7 θ).2 ^ 2)

end

end awesome_exams.ma102a.final.y2022_spring.p7
