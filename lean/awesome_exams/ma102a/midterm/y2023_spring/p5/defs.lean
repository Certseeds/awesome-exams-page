module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p5

@[expose] public section

/-!
# MA102a 2023 春 期中 第五题 的给定对象

- 5-1：空间曲线 $\mathbf r(t)=(ae^{-t}\cos t,ae^{-t}\sin t,bt)$（$a>0,b>0$）。
  参考答案给出
  $\mathbf r'(t)=(-ae^{-t}(\cos t+\sin t),ae^{-t}(\cos t-\sin t),b)$，
  $\|\mathbf r'(t)\|=\sqrt{2a^2e^{-2t}+b^2}=e^{-t}\sqrt{2a^2+b^2e^{2t}}$，
  单位切向量 $\mathbf T(t)=\mathbf r'(t)/\|\mathbf r'(t)\|$，
  $\mathbf r''(t)=(2ae^{-t}\sin t,-2ae^{-t}\cos t,0)$，
  $\mathbf r'\times\mathbf r''=(2abe^{-t}\cos t,2abe^{-t}\sin t,2a^2e^{-2t})$，
  曲率 $\kappa(t)=\frac{\|\mathbf r'\times\mathbf r''\|}{\|\mathbf r'\|^3}
  =\frac{2ae^t\sqrt{a^2+b^2e^{2t}}}{(2a^2+b^2e^{2t})^{3/2}}$。
- 5-2：曲面 $z=6-\frac{x^2}{a^2}-\frac{y^2}{b^2}$，即 $F(x,y,z)=0$，
  其中 $F(x,y,z)=z-6+\frac{x^2}{a^2}+\frac{y^2}{b^2}$。
  切平面用 $fderiv$（Fréchet 导数）在点 $(a,b,4)$ 处的核定义，即
  $\{q\mid (fderiv\,\mathbb R\,F\,(a,b,4))\,(q-q_0)=0\}$。
  参考答案给出点法式 $\frac2a(x-a)+\frac2b(y-b)+(z-4)=0$，即 $\frac{2x}a+\frac{2y}b+z=8$。
-/

/-- 空间坐标向量的三维叉积（坐标表示为 `x, (y, z)`）。 -/
def cross3 (u v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1)

/-- 三维欧氏向量的范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def norm3 (u : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)

/-- 5-1 空间曲线 $\mathbf r(t)=(ae^{-t}\cos t,ae^{-t}\sin t,bt)$。 -/
noncomputable def curve5 (a b t : ℝ) : ℝ × (ℝ × ℝ) :=
  (a * Real.exp (-t) * Real.cos t, a * Real.exp (-t) * Real.sin t, b * t)

/-- 5-1 切向量 $\mathbf r'(t)=(-ae^{-t}(\cos t+\sin t),ae^{-t}(\cos t-\sin t),b)$。 -/
noncomputable def tangent5 (a b t : ℝ) : ℝ × (ℝ × ℝ) :=
  (-(a * Real.exp (-t) * (Real.cos t + Real.sin t)),
    a * Real.exp (-t) * (Real.cos t - Real.sin t), b)

/-- 5-1 二阶导向量 $\mathbf r''(t)=(2ae^{-t}\sin t,-2ae^{-t}\cos t,0)$。 -/
noncomputable def secondTangent5 (a _b t : ℝ) : ℝ × (ℝ × ℝ) :=
  (2 * a * Real.exp (-t) * Real.sin t, -(2 * a * Real.exp (-t) * Real.cos t), 0)

/-- 5-1 单位切向量 $\mathbf T(t)=\mathbf r'(t)/\|\mathbf r'(t)\|$。 -/
noncomputable def unitTangent5 (a b t : ℝ) : ℝ × (ℝ × ℝ) :=
  let n := norm3 (tangent5 a b t)
  ((tangent5 a b t).1 / n, (tangent5 a b t).2.1 / n, (tangent5 a b t).2.2 / n)

/-- 5-1 曲率 $\kappa(t)=\|\mathbf r'(t)\times\mathbf r''(t)\|/\|\mathbf r'(t)\|^3$。 -/
noncomputable def curvature5 (a b t : ℝ) : ℝ :=
  norm3 (cross3 (tangent5 a b t) (secondTangent5 a b t)) / (norm3 (tangent5 a b t)) ^ 3

/-- 5-2 曲面隐式函数 $F(x,y,z)=z-6+\frac{x^2}{a^2}+\frac{y^2}{b^2}$。 -/
noncomputable def surfF5 (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 - 6 + p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2

/-- 5-2 曲面在点 $(a,b,4)$ 处的切平面（用 $F$ 在该点的 `fderiv` 核刻画）。 -/
noncomputable def tangentPlane5 (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q : ℝ × ℝ × ℝ |
    (fderiv ℝ (surfF5 a b) (a, b, 4)) (q.1 - a, q.2.1 - b, q.2.2 - 4) = 0}

end

end awesome_exams.ma102a.midterm.y2023_spring.p5
