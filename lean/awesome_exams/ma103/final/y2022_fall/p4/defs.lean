module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p4

open scoped Matrix

@[expose] public section

/-- 参数 `x` 落在第一象限开区间 `(0, π/2)`。 -/
def InFirstQuadrant (x : ℝ) : Prop :=
  0 < x ∧ x < Real.pi / 2

/-- 旋转矩阵 `R(φ) = [[cos φ, -sin φ], [sin φ, cos φ]]`。 -/
noncomputable def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

/-- 题面第二个因子中的矩阵 `[[cos α, sin α], [-sin α, cos α]] = R(-α)`。 -/
noncomputable def rotRight (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos α, Real.sin α; -Real.sin α, Real.cos α]

/-- 对角矩阵 `diag(9, 4)`。 -/
def diag94 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(9 : ℝ), 4]

/-- 第 4 题题面定义的矩阵
`A_n = R(θ)^n * diag(9, 4) * (rotRight α)^n`。 -/
noncomputable def An (n : ℕ) (θ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rot θ) ^ n * diag94 * (rotRight α) ^ n

/-- 计算后的闭式矩阵：`A_n = R(nθ) diag(9,4) R(-nα)` 的逐元素表达式。 -/
noncomputable def AnClosed (n : ℕ) (θ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![9 * Real.cos ((n : ℝ) * θ) * Real.cos ((n : ℝ) * α) +
        4 * Real.sin ((n : ℝ) * θ) * Real.sin ((n : ℝ) * α),
      9 * Real.cos ((n : ℝ) * θ) * Real.sin ((n : ℝ) * α) -
        4 * Real.sin ((n : ℝ) * θ) * Real.cos ((n : ℝ) * α);
      9 * Real.sin ((n : ℝ) * θ) * Real.cos ((n : ℝ) * α) -
        4 * Real.cos ((n : ℝ) * θ) * Real.sin ((n : ℝ) * α),
      9 * Real.sin ((n : ℝ) * θ) * Real.sin ((n : ℝ) * α) +
        4 * Real.cos ((n : ℝ) * θ) * Real.cos ((n : ℝ) * α)]

/-- 实方阵 `Q` 正交：`Qᵀ * Q = 1`。 -/
def IsOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- `2 × 2` 实矩阵 `A` 的奇异值分解 `A = U * diagonal σ * Vᵀ`，其中
`U, V` 正交且 `σ` 非负。 -/
def IsSVD2 (A U V : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) : Prop :=
  IsOrthogonal U ∧ IsOrthogonal V ∧ 0 ≤ σ 0 ∧ 0 ≤ σ 1 ∧
    A = U * Matrix.diagonal σ * Vᵀ

end

end awesome_exams.ma103.final.y2022_fall.p4
