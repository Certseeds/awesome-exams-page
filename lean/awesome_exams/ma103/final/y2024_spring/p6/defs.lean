module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-- 参数为 $\lambda$ 的二次型 $Q_\lambda$ 的对称矩阵：
$\begin{pmatrix} \lambda & 1 & 1 \\ 1 & \lambda & -1 \\ 1 & -1 & \lambda \end{pmatrix}$，
使 $Q_\lambda(x,y,z) = v^{\top} M_\lambda v$（$v=(x,y,z)^{\top}$）。 -/
def quadMat (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam, 1, 1; 1, lam, -1; 1, -1, lam]

/-- 实对称矩阵 $M$ 正定：对任意非零向量 $x \in \mathbb{R}^3$，$x^{\top} M x > 0$。 -/
def IsPositiveDefinite (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)

/-- 实对称矩阵 $M$ 负定：对任意非零向量 $x \in \mathbb{R}^3$，$x^{\top} M x < 0$。 -/
def IsNegativeDefinite (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, x ≠ 0 → x ⬝ᵥ (M *ᵥ x) < 0

end

end awesome_exams.ma103.final.y2024_spring.p6
