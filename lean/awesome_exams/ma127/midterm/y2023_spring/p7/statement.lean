module

public import awesome_exams.ma127.midterm.y2023_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p7

@[expose] public section

/-!
# MA127 2023 春 期中 第七题

原题面：设曲线
$$C:\ \mathbf r(t)=\sqrt2\cos t\,\mathbf i+\sin t\,\mathbf j
  +\sin t\,\mathbf k.$$
- 7-1：求曲线的单位切向量 $\mathbf T(t)$ 与主单位法向量 $\mathbf N(t)$；
- 7-2：求曲率 $\kappa(t)$。

答案：
- 7-1：
$$\mathbf T(t)=\frac1{\sqrt2}(-\sqrt2\sin t,\ \cos t,\ \cos t),\qquad
  \mathbf N(t)=\frac1{\sqrt2}(-\sqrt2\cos t,\ -\sin t,\ -\sin t);$$
- 7-2：$\kappa(t)=\dfrac1{\sqrt2}$。

推导：$\mathbf r'(t)=(-\sqrt2\sin t,\cos t,\cos t)$，
$|\mathbf r'(t)|=\sqrt2$；$\mathbf T'(t)=\frac1{\sqrt2}(-\sqrt2\cos t,-\sin t,-\sin t)$，
$|\mathbf T'(t)|=1$，故 $\mathbf N=\mathbf T'$，$\kappa=|\mathbf T'|/|\mathbf r'|=1/\sqrt2$。

形式化约定：
- `r7`,`vel7`,`euclidNorm7`,`T7`,`N7`,`curvature7` 见 `defs.lean`；
- 欧氏范数显式用 `euclidNorm7`（避免 `Fin 3 → ℝ` 上 `‖·‖` 的 sup 范数）；
- `T7` 定义为 $\mathbf r'/|\mathbf r'|$，`N7` 定义为
  $\mathbf T'/|\mathbf T'|$，曲率 `curvature7` 定义为
  $|\mathbf T'|/|\mathbf r'|$；
- 7-1 断言上述 $\mathbf T,\mathbf N$ 的显式公式，7-2 断言 $\kappa=1/\sqrt2$。
-/

/-- 第 7-1 题：曲线的单位切向量与主单位法向量分别为
$\frac1{\sqrt2}(-\sqrt2\sin t,\cos t,\cos t)$ 与
$\frac1{\sqrt2}(-\sqrt2\cos t,-\sin t,-\sin t)$。 -/
abbrev p7_1_stmt : Prop :=
  ∀ t : ℝ,
    T7 t = (1 / Real.sqrt 2) •
      ![-(Real.sqrt 2 * Real.sin t), Real.cos t, Real.cos t] ∧
    N7 t = (1 / Real.sqrt 2) •
      ![-(Real.sqrt 2 * Real.cos t), -(Real.sin t), -(Real.sin t)]

/-- 第 7-2 题：曲线的曲率为 $\kappa(t)=1/\sqrt2$。 -/
abbrev p7_2_stmt : Prop :=
  ∀ t : ℝ, curvature7 t = 1 / Real.sqrt 2

end

end awesome_exams.ma127.midterm.y2023_spring.p7
