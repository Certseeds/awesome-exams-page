module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p7

open scoped Matrix

@[expose] public section

/-- 两个 $n \times n$ 实矩阵相似：存在可逆实矩阵 $P$ 使 $P^{-1} A P = B$。 -/
def IsSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ P⁻¹ * A * P = B

/-- 实对称半正定矩阵：$A^{\top} = A$ 且对任意 $x \in \mathbb{R}^n$，
$x^{\top} A x \ge 0$。 -/
def IsPosSemidefinite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ = A ∧ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)

end

end awesome_exams.ma103.final.y2024_spring.p7
