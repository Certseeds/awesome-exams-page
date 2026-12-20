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

end

end awesome_exams.ma103.final.y2024_spring.p1_2
