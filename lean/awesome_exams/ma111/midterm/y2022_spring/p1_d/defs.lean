module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_d

@[expose] public section

open Matrix

/-- 域 `K` 上的两个 `n × n` 矩阵 `A`、`B` 合同：存在可逆矩阵
`P : Matrix (Fin n) (Fin n) K`（即 `P.det ≠ 0`）使得 `B = Pᵀ * A * P`。
这是合同变换 `A ↦ Pᵀ * A * P`，方向为把 `A` 变成 `B`（`Pᵀ * A * P = B`）；
由于 `det (Pᵀ) = det P`，取 `P` 为 `Pᵀ` 可知 `Pᵀ * A * P = B` 与 `P * A * Pᵀ = B`
是同一个关系，此处按题面惯例写作 `B = Pᵀ * A * P`。 -/
def AreCongruent {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, P.det ≠ 0 ∧ B = Pᵀ * A * P

end

end awesome_exams.ma111.midterm.y2022_spring.p1_d
