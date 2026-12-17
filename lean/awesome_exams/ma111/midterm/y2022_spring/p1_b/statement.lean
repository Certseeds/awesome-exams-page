module

public import awesome_exams.ma111.midterm.y2022_spring.p1_b.defs
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_b

@[expose] public section

/-- 第 1 题 (1-B)（判断题，答案“对”）：设 `K` 为任意域，`A`、`B` 为 `K` 上的两个
`3 × 3` 幂零矩阵（即各自存在正整数次幂等于零矩阵），则 `A` 与 `B` 相似
（存在可逆矩阵 `P` 使 `A * P = P * B`，等价于 `P⁻¹ * A * P = B`）当且仅当它们的最小
多项式相同（把矩阵视为 `K`-代数 `Matrix (Fin 3) (Fin 3) K` 中的元素，即
`minpoly K A = minpoly K B`）。 -/
abbrev p1_b_stmt : Prop :=
  ∀ (K : Type*) [Field K] (A B : Matrix (Fin 3) (Fin 3) K),
    IsNilpotentMatrix A → IsNilpotentMatrix B →
      (AreSimilar A B ↔ minpoly K A = minpoly K B)

end

end awesome_exams.ma111.midterm.y2022_spring.p1_b
