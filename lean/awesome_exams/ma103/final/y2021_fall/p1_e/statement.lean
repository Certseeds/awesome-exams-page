module

public import awesome_exams.ma103.final.y2021_fall.p1_e.defs
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_e

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-e 题

题面：每个正规算子都是可对角化的。

判断与数域说明：题面未指定数域。若限制在复内积空间上，复谱定理给出正规算子可酉对角化，
命题为真；但按字面（允许实内积空间）命题为假：`ℝ²` 上旋转 `90°` 的算子 `rot90` 满足
`rot90† = rot90ᵀ = -rot90`，因而是正规算子（`rot90 * rot90† = 1 = rot90† * rot90`），
但它在 `ℝ` 上没有特征值（特征多项式 `t² + 1` 无实根），故不可对角化。
这里形式化其否定（存在正规但不可对角化的实算子）。
-/

/-- 第 1-e 题的反例断言：存在正规算子不具有由特征向量组成的基（即不可对角化）。
具体取 `ℝ²` 上的 `rot90`。 -/
abbrev p1_e_stmt : Prop :=
  IsNormalOperator rot90 ∧
    ¬ ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ i : Fin 2, ∃ μ : ℝ, rot90 (b i) = μ • b i

end

end awesome_exams.ma103.final.y2021_fall.p1_e
