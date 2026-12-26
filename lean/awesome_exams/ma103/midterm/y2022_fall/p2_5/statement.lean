module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_5

open scoped Matrix

@[expose] public section

/-!
# MA103 2022 秋期中 填空题 2-5

设 `b` 为非零列向量，`η₁, η₂` 是 `A x = b` 的解，且 `λ₁ η₁ + λ₂ η₂`
也是 `A x = b` 的解，则 `λ₁, λ₂` 必满足 `λ₁ + λ₂ = 1`。
-/

/-- 2-5 题：非零右端项下，解的线性组合仍为解推出系数和为 `1`。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (eta1 eta2 : Fin n → ℝ)
    (lam1 lam2 : ℝ),
    b ≠ 0 →
    A *ᵥ eta1 = b →
    A *ᵥ eta2 = b →
    A *ᵥ (lam1 • eta1 + lam2 • eta2) = b →
    lam1 + lam2 = 1

end

end awesome_exams.ma103.midterm.y2022_fall.p2_5
