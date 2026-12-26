module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.CrossProduct

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p5

@[expose] public section

/-!
# MA127 2018 春 期中 第五题（螺旋线的法向量与曲率）的给定对象

题面螺旋线
$$\mathbf r(t)=(a\cos t)\,\mathbf i+(a\sin t)\,\mathbf j+(bt)\,\mathbf k,
\quad a,b\ge 0,\quad a^2+b^2\ne 0.$$
其速度与加速度向量为
$$\mathbf r'(t)=(-a\sin t,\ a\cos t,\ b),\qquad
  \mathbf r''(t)=(-a\cos t,\ -a\sin t,\ 0),$$
速率恒为 $|\mathbf r'(t)|=\sqrt{a^2+b^2}$。
曲率用标准公式 $\kappa=\dfrac{|\mathbf r'\times\mathbf r''|}{|\mathbf r'|^3}$；
单位切向量 $T=\mathbf r'/|\mathbf r'|$ 满足
$T'=\mathbf r''/\sqrt{a^2+b^2}$，故当 $a>0$ 时单位法向量
$N=T'/|T'|=\mathbf r''/|\mathbf r''|=(-\cos t,-\sin t,0)$。

注意：`Fin 3 → ℝ` 上的 `‖·‖` 是 Pi 的 sup 范数 $\max(|x|,|y|,|z|)$，
并非欧氏范数；因此这里显式定义欧氏范数 `euclidNorm5`
$\sqrt{x^2+y^2+z^2}$ 供曲率与单位法向量使用。
-/

/-- 第 5 题螺旋线的位置向量
$\mathbf r(t)=(a\cos t,\ a\sin t,\ bt)$。 -/
noncomputable def r5 (a b : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![a * Real.cos t, a * Real.sin t, b * t]

/-- 螺旋线速度向量 $\mathbf r'(t)=(-a\sin t,\ a\cos t,\ b)$。 -/
noncomputable def vel5 (a b : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![-a * Real.sin t, a * Real.cos t, b]

/-- 螺旋线加速度向量 $\mathbf r''(t)=(-a\cos t,\ -a\sin t,\ 0)$。 -/
noncomputable def acc5 (a _b : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![-a * Real.cos t, -a * Real.sin t, 0]

/-- $\mathbb R^3$ 向量 $(x,y,z)$ 的欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def euclidNorm5 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 螺旋线的曲率
$\kappa=\dfrac{|\mathbf r'(t)\times\mathbf r''(t)|}{|\mathbf r'(t)|^3}$
（使用欧氏范数 `euclidNorm5`）。 -/
noncomputable def curvature5 (a b : ℝ) (t : ℝ) : ℝ :=
  euclidNorm5 (crossProduct (vel5 a b t) (acc5 a b t)) /
    euclidNorm5 (vel5 a b t) ^ 3

/-- 螺旋线的单位法向量，按 $\mathbf r''(t)$ 归一化定义
（当 $a>0$ 时它等于单位切向量的导数归一 $T'/|T'|$），
使用欧氏范数 `euclidNorm5`。 -/
noncomputable def normal5 (a b : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (1 / euclidNorm5 (acc5 a b t)) • acc5 a b t

end

end awesome_exams.ma127.midterm.y2018_spring.p5
