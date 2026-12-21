module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_2

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-2 的给定对象

题面给出的极坐标累次积分为
$$\int_0^{\pi/2}\int_0^{\cos\theta}
  f(r\cos\theta,r\sin\theta)\,r\,dr\,d\theta.$$
其积分区域在极坐标下为
$$0\le\theta\le\frac\pi2,\qquad 0\le r\le\cos\theta.$$
由 $r=\cos\theta$ 得 $r^2=r\cos\theta$，即 $x^2+y^2=x$，
在直角坐标下（第一象限）为
$$0\le x\le1,\qquad 0\le y\le\sqrt{x-x^2},$$
对应选项 (D) 的累次积分
$$\int_0^1\int_0^{\sqrt{x-x^2}}f(x,y)\,dy\,dx.$$
-/

/-- 题面的极坐标累次积分。 -/
noncomputable def polarIntegral2_2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    ∫ r in (0 : ℝ)..Real.cos θ,
      f (r * Real.cos θ) (r * Real.sin θ) * r

/-- 选项 (A) 的直角坐标累次积分。 -/
noncomputable def cartesianAIntegral2_2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ∫ x in (0 : ℝ)..Real.sqrt (y - y ^ 2), f x y

/-- 选项 (B) 的直角坐标累次积分。 -/
noncomputable def cartesianBIntegral2_2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ∫ x in (0 : ℝ)..Real.sqrt (1 - y ^ 2), f x y

/-- 选项 (C) 的直角坐标累次积分。 -/
noncomputable def cartesianCIntegral2_2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..1, f x y

/-- 选项 (D) 的直角坐标累次积分。 -/
noncomputable def cartesianDIntegral2_2 (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in (0 : ℝ)..Real.sqrt (x - x ^ 2), f x y

end

end awesome_exams.ma127.final.y2019_spring.p2_2
