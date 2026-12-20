module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_2

open scoped Matrix

@[expose] public section

/-- 第 2-2 题给定的 `3 × 2` 实矩阵
`A = [[3, 2], [2, 3], [2, -2]]`。 -/
def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![3, 2; 2, 3; 2, -2]

/-- `2 × 2` 实矩阵 `Q` 是正交矩阵：`Qᵀ * Q = 1`。 -/
def IsOrthogonal2 (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- `s : Fin 2 → ℝ` 是 `3 × 2` 实矩阵 `A` 的奇异值（按任意次序）：
`0 ≤ s i`，且 `Aᵀ * A` 可被正交矩阵 `Q` 对角化为 `diagonal (fun i => (s i)²)`，
即 `Aᵀ * A = Q * diagonal (s_i²) * Qᵀ`。 -/
def AreSingularValues (A : Matrix (Fin 3) (Fin 2) ℝ) (s : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsOrthogonal2 Q ∧
        Aᵀ * A = Q * Matrix.diagonal (fun i => s i ^ 2) * Qᵀ

end

end awesome_exams.ma103.final.y2022_fall.p2_2
