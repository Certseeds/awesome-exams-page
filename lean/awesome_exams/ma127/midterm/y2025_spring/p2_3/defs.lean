module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.CrossProduct

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_3

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-3 的给定对象

题面螺旋线
$$\mathbf r(t)=(a\cos t)\,\mathbf i+(a\sin t)\,\mathbf j+(bt)\,\mathbf k,
\quad a,b\ge0,\quad a^2+b^2\ne0,$$
求任意一点的曲率。

本题无答案文件，结论为主代理演算核定：$\kappa=\frac{a}{a^2+b^2}$。
速度 $\mathbf r'(t)=(-a\sin t,a\cos t,b)$，
加速度 $\mathbf r''(t)=(-a\cos t,-a\sin t,0)$；
$\mathbf r'\times\mathbf r''=(ab\sin t,-ab\cos t,a^2)$，
$|\mathbf r'\times\mathbf r''|=a\sqrt{a^2+b^2}$（因 $a\ge0$），
$|\mathbf r'|=\sqrt{a^2+b^2}$，故
$$\kappa=\frac{|\mathbf r'\times\mathbf r''|}{|\mathbf r'|^3}
=\frac{a}{a^2+b^2}.$$

注意：`Fin 3` $\to\mathbb R$ 上的 `‖·‖` 是 Pi 的 sup 范数，
并非欧氏范数，故显式定义欧氏范数 `eNorm23` $=\sqrt{x^2+y^2+z^2}$。
-/

/-- 第 2-3 题螺旋线的速度向量
$\mathbf r'(t)=(-a\sin t,\ a\cos t,\ b)$。 -/
noncomputable def vel23 (a b t : ℝ) : Fin 3 → ℝ :=
  ![-a * Real.sin t, a * Real.cos t, b]

/-- 第 2-3 题螺旋线的加速度向量
$\mathbf r''(t)=(-a\cos t,\ -a\sin t,\ 0)$。 -/
noncomputable def acc23 (a : ℝ) (_b : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![-a * Real.cos t, -a * Real.sin t, 0]

/-- $\mathbb R^3$ 向量 $(x,y,z)$ 的欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def eNorm23 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 第 2-3 题螺旋线的曲率
$\kappa=\dfrac{|\mathbf r'(t)\times\mathbf r''(t)|}{|\mathbf r'(t)|^3}$
（使用欧氏范数 `eNorm23`）。 -/
noncomputable def curv23 (a b t : ℝ) : ℝ :=
  eNorm23 (crossProduct (vel23 a b t) (acc23 a b t)) /
    eNorm23 (vel23 a b t) ^ 3

end

end awesome_exams.ma127.midterm.y2025_spring.p2_3
