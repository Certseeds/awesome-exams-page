module

public import awesome_exams.ma103.final.y2024_spring.p1_3.defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-3

题面：设 $A$ 为 $n \times n$ 实矩阵。若对任意 $x \in \mathbb{R}^n$ 都有 $x^{\top} A x = 0$，则 ( )
(A) $|A| = 0$；(B) $A^{\top} = -A$；(C) $A = 0$；(D) $A$ 的特征值全为零。

正确选项为 (B)：$x^{\top} A x = x^{\top} \frac{A + A^{\top}}{2} x$，该二次型恒零当且仅当
对称部分 $\frac{A + A^{\top}}{2} = 0$，即 $A^{\top} = -A$（反称矩阵）。
(A)、(C)、(D) 均不必然成立：例如 $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ 满足条件，
但 $|A| = 1 \ne 0$、$A \ne 0$，其复特征值为 $\pm i$，也不是全为零（实数域上无特征值）。
本命题陈述从题设推出正确选项 (B)。
-/

/-- 1-3：若对所有 $x \in \mathbb{R}^n$ 有 $x^{\top} A x = 0$，则 $A^{\top} = -A$（选项 B）；
同时以反例 $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ 排除 (A)、(C)、(D)。 -/
abbrev p1_3_stmt : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), QuadraticFormVanishes A → Aᵀ = -A) ∧
  (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
    QuadraticFormVanishes A ∧ A.det ≠ 0 ∧ A ≠ 0 ∧
      ∃ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧
        A.map Complex.ofReal *ᵥ v = μ • v ∧ μ ≠ 0)

end

end awesome_exams.ma103.final.y2024_spring.p1_3
