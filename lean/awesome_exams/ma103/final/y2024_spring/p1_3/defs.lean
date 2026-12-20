module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_3

open scoped Matrix

@[expose] public section

/-- 实二次型 $x^{\top} A x$ 对所有 $x \in \mathbb{R}^n$ 恒为零。 -/
def QuadraticFormVanishes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = 0

end

end awesome_exams.ma103.final.y2024_spring.p1_3
