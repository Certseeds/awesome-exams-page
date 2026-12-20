module

public import awesome_exams.ma103.final.y2023_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p4

open scoped Matrix

@[expose] public section

/-- 第 4 题：给出的 $Q$ 是正交矩阵（$Q^{\top} Q = I$），且存在主对角元全为正的
上三角矩阵 $R$ 使 $A = Q R$（即 $Q$ 是 $A$ 的标准 $Q R$ 分解中唯一的正交因子）。 -/
abbrev p4_stmt : Prop :=
  matQᵀ * matQ = 1 ∧
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      IsUpperTriangular R ∧ (∀ i : Fin 3, 0 < R i i) ∧ matA = matQ * R

end

end awesome_exams.ma103.final.y2023_fall.p4
