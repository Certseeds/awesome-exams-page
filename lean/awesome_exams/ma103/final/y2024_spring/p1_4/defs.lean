module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_4

open scoped Matrix

@[expose] public section

/-- 实数方阵 $A$ 可对角化：存在可逆实矩阵 $P$ 与对角矩阵 $D$ 使
$P^{-1} A P = D$。 -/
def IsDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ), IsUnit P ∧
    ∃ d : Fin n → ℝ, P⁻¹ * A * P = Matrix.diagonal d

/-- 选项 (A) 给出的 $3 \times 3$ 实矩阵
$\begin{pmatrix} 0 & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 2 & 1 \end{pmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 1, 0, 0; 0, 2, 1]

end

end awesome_exams.ma103.final.y2024_spring.p1_4
