module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_2

open scoped Matrix

@[expose] public section

/-- 实数方阵 $A$ 以实数 $\mu$ 为特征值：存在非零列向量 $v$ 使 $A v = \mu v$。 -/
def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v

/-- 实矩阵 $A = U \Sigma V^{\top}$ 的奇异值分解（$U, V$ 正交、$\Sigma$ 非负对角形）。 -/
def IsSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
    (∀ i j, i.val ≠ j.val → S i j = 0) ∧
    (∀ i j, i.val = j.val → 0 ≤ S i j) ∧
    A = U * S * Vᵀ

end

end awesome_exams.ma103.final.y2024_spring.p1_2
