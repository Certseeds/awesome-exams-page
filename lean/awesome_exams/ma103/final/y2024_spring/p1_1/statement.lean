module

public import awesome_exams.ma103.final.y2024_spring.p1_1.defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-1

题面：设 $A$ 为 $m \times m$ 实对称矩阵，问下列断言中哪一个是假的：
(A) 若 $v_1, v_2$ 为 $m$ 维实列向量且 $A v_1 = v_1$、$A v_2 = 0$，则 $v_1$ 与 $v_2$ 正交；
(B) 存在实可逆矩阵 $P$ 使 $P^{-1} A P$ 为对角矩阵；
(C) $A$ 有 $m$ 个互不相同的特征值；
(D) $A$ 的互异特征值的代数重数之和为 $m$。

正确选项为 (C)：实对称矩阵未必有 $m$ 个互异特征值，例如单位矩阵 $I_m$
（$m \ge 1$）的特征值全为 $1$。(A) 由实对称矩阵不同特征值的特征子空间互相正交成立；
(B) 由实对称矩阵可正交对角化成立；(D) 对实对称矩阵（特征多项式在 $\mathbb{R}$ 上完全分裂）
及一般复方阵均成立（特征多项式次数为 $m$）。
因此本命题实质断言 (C) 作为全称断言是假的，即存在实对称方阵没有 $m$ 个互异特征值。
-/

/-- 1-1：全称断言 (C) 为假（存在 `m > 0` 的实对称方阵如 `I₂` 没有 `m` 个互异特征值）；
同时断言 (A)、(B)、(D) 对任意 `m × m` 实对称矩阵均成立。 -/
abbrev p1_1_stmt : Prop :=
  (∃ (m : ℕ) (_hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm ∧ ¬ HasMDistinctEigenvalues A) ∧
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (v₁ v₂ : Fin m → ℝ),
    A.IsSymm → A *ᵥ v₁ = v₁ → A *ᵥ v₂ = 0 → dotProduct v₁ v₂ = 0) ∧
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm →
      ∃ (P : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ),
        IsUnit P ∧ P⁻¹ * A * P = Matrix.diagonal d) ∧
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    A.IsSymm → A.charpoly.roots.card = m)

end

end awesome_exams.ma103.final.y2024_spring.p1_1
