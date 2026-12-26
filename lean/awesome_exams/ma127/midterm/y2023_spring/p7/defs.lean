module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p7

@[expose] public section

/-!
# MA127 2023 春 期中 第七题（曲线的单位切向量、主法向量与曲率）的给定对象

题面曲线
$$\mathbf r(t)=(\sqrt2\cos t,\ \sin t,\ \sin t).$$
其速度 $\mathbf r'(t)=(-\sqrt2\sin t,\ \cos t,\ \cos t)$，
速率 $|\mathbf r'(t)|=\sqrt{2\sin^2t+2\cos^2t}=\sqrt2$。
单位切向量
$$\mathbf T(t)=\frac{\mathbf r'(t)}{|\mathbf r'(t)|}
 =\frac1{\sqrt2}(-\sqrt2\sin t,\cos t,\cos t),$$
且
$$\mathbf T'(t)=\frac1{\sqrt2}(-\sqrt2\cos t,-\sin t,-\sin t),
  \qquad |\mathbf T'(t)|=1,$$
故主法向量 $\mathbf N(t)=\mathbf T'(t)/|\mathbf T'(t)|=\mathbf T'(t)$，
曲率 $\kappa(t)=|\mathbf T'(t)|/|\mathbf r'(t)|=1/\sqrt2$。

注意：`Fin 3 → ℝ` 上的 `‖·‖` 是 Pi 的 sup 范数
$\max(|x|,|y|,|z|)$，并非欧氏范数，故这里显式定义欧氏范数
`euclidNorm7` $=\sqrt{x^2+y^2+z^2}$ 供单位切向量、法向量与曲率使用。
-/

/-- 第 7 题曲线的位置向量
$\mathbf r(t)=(\sqrt2\cos t,\ \sin t,\ \sin t)$。 -/
noncomputable def r7 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt 2 * Real.cos t, Real.sin t, Real.sin t]

/-- 曲线速度向量
$\mathbf r'(t)=(-\sqrt2\sin t,\ \cos t,\ \cos t)$。 -/
noncomputable def vel7 (t : ℝ) : Fin 3 → ℝ :=
  ![-Real.sqrt 2 * Real.sin t, Real.cos t, Real.cos t]

/-- $\mathbb R^3$ 向量 $(x,y,z)$ 的欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def euclidNorm7 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 单位切向量 $\mathbf T(t)=\mathbf r'(t)/|\mathbf r'(t)|$
（欧氏范数 `euclidNorm7`）。 -/
noncomputable def T7 (t : ℝ) : Fin 3 → ℝ :=
  (1 / euclidNorm7 (vel7 t)) • vel7 t

/-- 主单位法向量 $\mathbf N(t)=\mathbf T'(t)/|\mathbf T'(t)|$
（欧氏范数 `euclidNorm7`）。 -/
noncomputable def N7 (t : ℝ) : Fin 3 → ℝ :=
  (1 / euclidNorm7 (deriv T7 t)) • deriv T7 t

/-- 曲率 $\kappa(t)=|\mathbf T'(t)|/|\mathbf r'(t)|$
（欧氏范数 `euclidNorm7`）。 -/
noncomputable def curvature7 (t : ℝ) : ℝ :=
  euclidNorm7 (deriv T7 t) / euclidNorm7 (vel7 t)

end

end awesome_exams.ma127.midterm.y2023_spring.p7
