module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# MA127 2024 春 期中 选择题 1-1 的给定对象

回忆版题面只保留考点："点 $(x,y,z)$ 到平面 $Ax+By+Cz=D$ 的距离是"，
未给出具体数据与选项。答案为
$$\frac{|Ax_0+By_0+Cz_0-D|}{\sqrt{A^2+B^2+C^2}}.$$
这里把“点到平面的距离”形式化为：动点 $Q$ 取遍平面
$Ax+By+Cz=D$ 上所有点，`distToPlane11` 为 $Q$ 到定点
$P=(x_0,y_0,z_0)$ 的欧氏距离所成的集合，命题断言给定公式是该集合的最小值。

注意：`Fin 3 → ℝ` 上的 `‖·‖` 是 Pi 的 sup 范数
$\max(|x|,|y|,|z|)$，并非欧氏范数，故这里显式定义欧氏范数 `euclidNorm11`。
-/

/-- 定点 $(x_0,y_0,z_0)$ 对应的位置向量。 -/
def point11 (x0 y0 z0 : ℝ) : Fin 3 → ℝ := ![x0, y0, z0]

/-- $\mathbb R^3$ 向量 $(x,y,z)$ 的欧氏范数 $\sqrt{x^2+y^2+z^2}$。 -/
noncomputable def euclidNorm11 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

/-- 点 $P=(x_0,y_0,z_0)$ 到平面 $Ax+By+Cz=D$ 上所有点的欧氏距离所成的集合。 -/
noncomputable def distToPlane11 (A B C D x0 y0 z0 : ℝ) : Set ℝ :=
  {d : ℝ | ∃ Q : Fin 3 → ℝ,
    A * Q 0 + B * Q 1 + C * Q 2 = D ∧
    d = euclidNorm11 (fun i => Q i - point11 x0 y0 z0 i)}

end

end awesome_exams.ma127.midterm.y2024_spring.p1_1
