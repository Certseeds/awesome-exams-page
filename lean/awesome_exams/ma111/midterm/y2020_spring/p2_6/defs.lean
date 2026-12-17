module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_6

@[expose] public section

/-- 复 `n × n` 矩阵 `N` 幂零：存在正整数 `k : ℕ` 使得 `N ^ k = 0`，
其中 `N ^ k` 为矩阵乘法下的幂（零矩阵取 `k = 1` 即幂零）。 -/
def IsNilpotentMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

/-- 复 `n × n` 矩阵 `N`、`B` 相合：存在可逆矩阵 `P : Matrix (Fin n) (Fin n) ℂ`
（即 `P.det ≠ 0`）使得 `B = Pᵀ * N * P`（相合变换 `N ↦ Pᵀ N P`）。
由于 `det (Pᵀ) = det P`，取 `P` 为 `Pᵀ` 可知这与 `B = P * N * Pᵀ`
是同一个关系；此处按题面惯例写作 `B = Pᵀ * N * P`。 -/
def AreCongruent {n : ℕ} (N B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ B = Matrix.transpose P * N * P

end

end awesome_exams.ma111.midterm.y2020_spring.p2_6
