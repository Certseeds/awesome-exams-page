module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p7

open scoped Matrix

@[expose] public section

/-- 实方阵 `M` 可对角化：存在可逆实矩阵 `P`（`IsUnit P.det`）与实对角矩阵 `D`
使得 `P⁻¹ * M * P = D`。 -/
def IsDiagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P D : Matrix (Fin n) (Fin n) ℝ),
    IsUnit P.det ∧ Matrix.IsDiag D ∧ P⁻¹ * M * P = D

/-- 实方阵 `A` 有 `n` 个互异实特征值：其 `n` 次实特征多项式在 $\mathbb{R}$ 上完全分裂
（`Splits`）且无重根（`roots.Nodup`）。在域 $\mathbb{R}$ 上这与“`A` 有 `n` 个互异特征值”
等价，也等价于 `A` 可在 $\mathbb{R}$ 上对角化且对角元两两互异。 -/
def HasNDistinctRealEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.charpoly.Splits ∧ A.charpoly.roots.Nodup

/-- 将实方阵自然嵌入为复方阵 `M.map Complex.ofReal`。 -/
def toComplex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- 实方阵 `M` 在 $\mathbb{C}$ 上可对角化：存在可逆复矩阵 `P` 与复对角矩阵 `D`
使得 `P⁻¹ * toComplex M * P = D`。 -/
def IsDiagonalizableComplex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P D : Matrix (Fin n) (Fin n) ℂ),
    IsUnit P.det ∧ Matrix.IsDiag D ∧ P⁻¹ * toComplex M * P = D

/-- 实方阵 `A` 在 $\mathbb{C}$ 中有 `n` 个互异特征值：复化矩阵 `toComplex A` 的特征多项式
在 $\mathbb{C}$ 中无重根（由代数基本定理自动完全分裂，故恰有 `n` 个互异复根）。 -/
def HasNDistinctComplexEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (toComplex A).charpoly.roots.Nodup

end

end awesome_exams.ma103.final.y2023_fall.p7
