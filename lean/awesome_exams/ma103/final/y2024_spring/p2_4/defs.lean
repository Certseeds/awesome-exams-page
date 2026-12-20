module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_4

open scoped Matrix

@[expose] public section

/-- 题设中含参数 $a, b$ 的 $3 \times 3$ 矩阵
$\begin{pmatrix} 1 & a & 1 \\ a & b & a \\ 1 & a & 1 \end{pmatrix}$。 -/
def matA (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, 1; a, b, a; 1, a, 1]

/-- 题设中的对角矩阵 $\operatorname{diag}(2, b, 0)$。 -/
def matB (b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0; 0, b, 0; 0, 0, 0]

/-- 两个 $n \times n$ 实矩阵相似：存在可逆实矩阵 $P$ 使 $P^{-1} A P = B$。 -/
def IsSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ P⁻¹ * A * P = B

end

end awesome_exams.ma103.final.y2024_spring.p2_4
