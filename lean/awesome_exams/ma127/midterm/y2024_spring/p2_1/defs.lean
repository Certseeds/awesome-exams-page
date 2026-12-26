module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_1

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-1 的给定对象

原题面：螺旋线（helix）
$$\mathbf r_1(t)=\cos t\,\mathbf i+\sin t\,\mathbf j+t\,\mathbf k$$
和曲线（curve）
$$\mathbf r_2(t)=(1+t)\,\mathbf i+8t^2\,\mathbf j+7t^3\,\mathbf k$$
在点 $(1,0,0)$ 相交，求它们在交点处的夹角。

两曲线都在 $t=0$ 处经过 $(1,0,0)$：
$\mathbf r_1(0)=\mathbf r_2(0)=(1,0,0)$。
切向量为
$$\mathbf r_1'(0)=(0,1,1),\qquad \mathbf r_2'(0)=(1,0,0),$$
点积为 $0$，故夹角为 $\pi/2$。

注意：`Fin 3 → ℝ` 上的 `‖·‖` 是 Pi 的 sup 范数，并非欧氏范数，
故这里显式定义欧氏范数 `euclidNorm21`。
-/

/-- 第 2-1 题螺旋线 $\mathbf r_1(t)=(\cos t,\sin t,t)$。 -/
noncomputable def r1_21 (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos t, Real.sin t, t]

/-- 第 2-1 题曲线 $\mathbf r_2(t)=(1+t,8t^2,7t^3)$。 -/
noncomputable def r2_21 (t : ℝ) : Fin 3 → ℝ :=
  ![1 + t, 8 * t ^ 2, 7 * t ^ 3]

/-- $\mathbb R^3$ 向量 $(x,y,z)$ 的欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def euclidNorm21 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

end

end awesome_exams.ma127.midterm.y2024_spring.p2_1
