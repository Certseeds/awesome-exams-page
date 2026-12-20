module

public import awesome_exams.ma103.final.y2023_fall.p5.defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p5

open scoped Matrix

@[expose] public section

/-- 第 5-a 题：给定的复矩阵 $A$ 是 Hermite 矩阵，即 $A^{H} = A$。 -/
abbrev p5_a_stmt : Prop :=
  Matrix.IsHermitian matA

/-- 第 5-b 题：$A$ 的全部特征值为 $0,-1,2$，且对任意特征值 $\lambda$ 与任意非零向量 $x$，
$Ax = \lambda x$ 当且仅当 $\lambda = 0$ 且 $x$ 是 $(1,0,-1)$ 的非零数乘，或
$\lambda = -1$ 且 $x$ 是 $(1,-i,1)$ 的非零数乘，或 $\lambda = 2$ 且 $x$ 是 $(1,2i,1)$
的非零数乘。 -/
abbrev p5_b_stmt : Prop :=
  (∀ lam : ℂ, (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ Matrix.mulVec matA x = lam • x) ↔
      lam = 0 ∨ lam = -1 ∨ lam = 2) ∧
    (∀ (lam : ℂ) (x : Fin 3 → ℂ), x ≠ 0 →
      (Matrix.mulVec matA x = lam • x ↔
        (lam = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evec0) ∨
        (lam = -1 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evecNeg1) ∨
        (lam = 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ x = c • evec2)))

/-- 第 5-c 题：给出的矩阵 $U$ 是酉矩阵（$U^{H} U = I$），且
$U^{H} A U = \operatorname{diag}(0,-1,2)$，即 $A$ 可被酉对角化。 -/
abbrev p5_c_stmt : Prop :=
  matUᴴ * matU = 1 ∧ matUᴴ * matA * matU = diagEigen

/-- 第 5 题总命题：`5-a`、`5-b`、`5-c` 的合取。 -/
abbrev p5_stmt : Prop :=
  p5_a_stmt ∧ p5_b_stmt ∧ p5_c_stmt

end

end awesome_exams.ma103.final.y2023_fall.p5
