module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p6

open scoped Matrix

@[expose] public section

/-- 欧氏范数 `‖a‖ = sqrt(a₁² + ⋯ + aₙ²)`。 -/
noncomputable def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

/-- 实方阵 `Q` 正交：`Qᵀ * Q = 1`。 -/
def IsOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- 将 `x : ℝⁿ` 视为 `1 × n` 行矩阵 `xᵀ`。 -/
def rowMat {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  fun _ j => x j

/-- `1 × n` 矩阵 `xᵀ` 的零空间 `N(xᵀ) = {v ∈ ℝⁿ | xᵀ v = 0}`，
作为 `ℝⁿ` 的子空间。 -/
def nullSpace {n : ℕ} (x : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (rowMat x))

/-- 族 `α : Fin (n - 1) → ℝⁿ` 给出零空间 `N(xᵀ)` 的一组基：
每个 `α i ∈ N(xᵀ)`，`α` 线性无关且张成 `N(xᵀ)`。 -/
def IsBasisOfNullspace {n : ℕ} (x : Fin n → ℝ)
    (α : Fin (n - 1) → (Fin n → ℝ)) : Prop :=
  (∀ i, α i ∈ nullSpace x) ∧
    LinearIndependent ℝ α ∧
    Submodule.span ℝ (Set.range α) = nullSpace x

/-- 将 `α₁ := x` 与零空间的一组基 `α₂, …, αₙ`（由 `α` 给出）合并为
长度为 `n` 的向量族 `augFamily n hn x α : Fin n → ℝⁿ`。 -/
def augFamily (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ)
    (α : Fin (n - 1) → (Fin n → ℝ)) : Fin n → (Fin n → ℝ) :=
  fun i =>
    Fin.cons (α := fun _ => (Fin n → ℝ)) x α
      (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt hn)).symm i)

/-- 以向量族 `v : Fin n → ℝⁿ` 的各向量为列的 `n × n` 矩阵。 -/
def colMatrix {n : ℕ} (v : Fin n → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (v j) i

/-- 方阵 `R` 为上三角矩阵：当 `j < i`（即对角线下方）时 `R i j = 0`。 -/
def IsUpperTriangular {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → R i j = 0

end

end awesome_exams.ma103.final.y2022_fall.p6
