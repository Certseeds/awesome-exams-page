module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p5

open MeasureTheory

@[expose] public section

/-!
# MA127 2024 春 期末 第五题的给定对象

题面：用变换计算
$$\iint_R (x-y)^2\sin^2(x+y)\,dx\,dy,$$
其中 $R$ 是以 $(\pi,0)$、$(2\pi,\pi)$、$(\pi,2\pi)$、$(0,\pi)$
为顶点的平行四边形。

这里 `region5` 直接由上述四个顶点的凸包定义，
`integral5` 为二维 Lebesgue 积分
$\iint_R (x-y)^2\sin^2(x+y)\,dx\,dy$。
-/

/-- $\mathbb R^2$ 中的点，坐标 `0,1` 对应 $(x,y)$。 -/
abbrev P2 := Fin 2 → ℝ

/-- 平行四边形区域 $R$：以 $(\pi,0)$、$(2\pi,\pi)$、$(\pi,2\pi)$、$(0,\pi)$
为顶点的凸包。 -/
noncomputable def region5 : Set P2 :=
  convexHull ℝ
    ({![Real.pi, 0], ![2 * Real.pi, Real.pi], ![Real.pi, 2 * Real.pi], ![0, Real.pi]} : Set P2)

/-- 第五题的二重积分
$\iint_R (x-y)^2\sin^2(x+y)\,dx\,dy$。 -/
noncomputable def integral5 : ℝ :=
  ∫ p in region5, (p 0 - p 1) ^ 2 * (Real.sin (p 0 + p 1)) ^ 2

end

end awesome_exams.ma127.final.y2024_spring.p5
