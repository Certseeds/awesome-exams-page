module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_4

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-4

原题面：非零向量 $\mathbf u$ 与 $\mathbf v$ 平行当且仅当
$\mathbf u\times\mathbf v=\mathbf 0$。

答案：**对**。对 $\mathbb R^3$ 中两个非零向量，$(\mathbf u\times\mathbf v)=0$
等价于二者线性相关，即存在实数 $c$ 使 $\mathbf v=c\mathbf u$
（包含同向 $c>0$ 与反向 $c<0$）。

形式化约定：
- 向量类型取 `Fin 3 → ℝ`，零向量记为 `0`；
- 平行定义为“是实数倍”：`∃ c : ℝ, v = c • u`；
- 叉积使用 Mathlib 的 `crossProduct`；命题直接断言题面双向等价。
-/

/-- 第 1-4 题（判断为真）：$\mathbb R^3$ 中两个非零向量平行
当且仅当它们的叉积为零向量。 -/
abbrev p1_4_stmt : Prop :=
  ∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
    ((∃ c : ℝ, v = c • u) ↔ crossProduct u v = 0)

end

end awesome_exams.ma127.midterm.y2018_spring.p1_4
