module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_3

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-3 的给定对象

题面曲线
$$\mathbf r(t)=(e^t\cos t)\,\mathbf i+(e^t\sin t)\,\mathbf j,
\quad t\in\mathbb R.$$

本题无答案文件，结论为主代理演算核定：
$$\mathbf r'(t)=(e^t(\cos t-\sin t),\ e^t(\sin t+\cos t)),$$
$\mathbf r(t)\cdot\mathbf r'(t)=e^{2t}$，$|\mathbf r(t)|=e^t$，
$|\mathbf r'(t)|=\sqrt2\,e^t$，故夹角余弦
$$\frac{\mathbf r\cdot\mathbf r'}{|\mathbf r|\,|\mathbf r'|}
=\frac1{\sqrt2}=\cos\frac\pi4,$$
正确选项为 (A)。

注意：`Fin 2` $\to\mathbb R$ 上的 `‖·‖` 是 Pi 的 sup 范数
$\max(|x|,|y|)$，并非欧氏范数，故这里显式定义欧氏范数 `eNorm2`
$=\sqrt{x^2+y^2}$。
-/

/-- 第 1-3 题曲线的位置向量
$\mathbf r(t)=(e^t\cos t,\ e^t\sin t)$。 -/
noncomputable def r13 (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp t * Real.cos t, Real.exp t * Real.sin t]

/-- $\mathbb R^2$ 向量 $(x,y)$ 的欧氏范数 $\sqrt{x^2+y^2}$。 -/
noncomputable def eNorm2 (v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

end

end awesome_exams.ma127.midterm.y2025_spring.p1_3
