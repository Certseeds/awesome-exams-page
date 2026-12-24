module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_3

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-3 的给定对象

题面：曲线
$\mathbf r(t)=e^t\cos t\,\mathbf i+e^t\sin t\,\mathbf j+2\,\mathbf k$
的曲率 $\kappa=$ $\underline{\quad\quad\quad}$。

这里按标准参数曲线曲率公式
$$\kappa(t)=\frac{\|\mathbf r'(t)\times\mathbf r''(t)\|}
{\|\mathbf r'(t)\|^3}$$
定义 `curvature23`，其中速度、加速度逐坐标求导，叉积与范数按标准三维定义。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 题设曲线 $\mathbf r(t)=(e^t\cos t,\ e^t\sin t,\ 2)$。 -/
noncomputable def curve23 (t : ℝ) : P3 :=
  ![Real.exp t * Real.cos t, Real.exp t * Real.sin t, 2]

/-- 速度向量 $\mathbf r'(t)$。 -/
noncomputable def vel23 (t : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => curve23 s i) t

/-- 加速度向量 $\mathbf r''(t)$。 -/
noncomputable def acc23 (t : ℝ) : P3 :=
  fun i : Fin 3 => deriv (fun s : ℝ => vel23 s i) t

/-- 三维叉积 $u\times v$。 -/
def cross3 (u v : P3) : P3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- 三维向量的欧氏范数。 -/
noncomputable def norm3 (u : P3) : ℝ :=
  Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

/-- 曲线在参数 $t$ 处的曲率
$\kappa(t)=\|\mathbf r'(t)\times\mathbf r''(t)\|/\|\mathbf r'(t)\|^3$。 -/
noncomputable def curvature23 (t : ℝ) : ℝ :=
  norm3 (cross3 (vel23 t) (acc23 t)) / (norm3 (vel23 t)) ^ 3

end

end awesome_exams.ma127.final.y2023_spring.p2_3
