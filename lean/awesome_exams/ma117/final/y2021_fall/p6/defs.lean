module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p6

@[expose] public section

/-!
# MA117 2021 秋 期末 第 6 题（解答题）的给定对象

原题面：在半径为 $R$ 的圆内接等腰三角形中，周长最大可能是多少？请说明理由。

答案：最大周长为 $3\sqrt3\,R$，当且仅当三角形为等边三角形时取得。

几何参数化：任何圆内接等腰三角形都有一条对称轴；该轴经过圆心与一个顶点。
经旋转可设该顶点为 $A=(0,R)$，另外两个顶点关于 $y$ 轴对称，可写成
$$B(\theta)=(R\sin\theta,-R\cos\theta),\quad
C(\theta)=(-R\sin\theta,-R\cos\theta),\qquad 0\le\theta\le\pi.$$
此时 $A,B,C$ 均在圆 $x^2+y^2=R^2$ 上，且 $AB=AC$，故确为圆内接等腰三角形；
反之任意圆内接等腰三角形经旋转后都可取到这种形式。

记 $t=\theta/2\in[0,\pi/2]$。由距离公式，
$$AB=AC=2R\cos t,\qquad BC=2R\sin\theta=4R\sin t\cos t,$$
故周长
$$P(\theta)=4R\cos t(1+\sin t).$$
令 $g(t)=\cos t(1+\sin t)$，则
$g'(t)=-\sin t+\cos^2t-\sin^2t=-(2\sin t-1)(\sin t+1)$，
在 $t\in[0,\pi/2]$ 上唯一驻点为 $\sin t=\frac12$，即 $t=\frac\pi6$，
$\theta=\frac\pi3$。此时
$$P=4R\cdot\frac{\sqrt3}{2}\cdot\frac32=3\sqrt3\,R,$$
且对应三边均为 $\sqrt3 R$（等边三角形），端点处 $P\le4R<3\sqrt3 R$。
-/

/-- 平面 $\mathbb R^2$ 中两点 $P,Q$ 的欧氏距离。 -/
noncomputable def euclidDist (P Q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2)

/-- 圆内接等腰三角形的顶点 $A=(0,R)$。 -/
noncomputable def triA (R : ℝ) : ℝ × ℝ := (0, R)

/-- 圆内接等腰三角形的底顶点 $B=(R\sin\theta,-R\cos\theta)$。 -/
noncomputable def triB (R θ : ℝ) : ℝ × ℝ :=
  (R * Real.sin θ, -(R * Real.cos θ))

/-- 圆内接等腰三角形的底顶点 $C=(-R\sin\theta,-R\cos\theta)$。 -/
noncomputable def triC (R θ : ℝ) : ℝ × ℝ :=
  (-(R * Real.sin θ), -(R * Real.cos θ))

/-- 参数 $\theta$ 对应的内接等腰三角形周长 $AB+AC+BC$。 -/
noncomputable def perim6 (R θ : ℝ) : ℝ :=
  euclidDist (triA R) (triB R θ) +
    euclidDist (triA R) (triC R θ) +
    euclidDist (triB R θ) (triC R θ)

end

end awesome_exams.ma117.final.y2021_fall.p6
