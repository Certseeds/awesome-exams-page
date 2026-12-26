module

public import awesome_exams.ma103.final.y2024_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-2

题面：设 $A$ 为 $m \times n$ 实矩阵，$U \Sigma V^{\top}$ 为其奇异值分解，问下列断言中哪一个是假的：
(A) $U$ 的列是 $A A^{\top}$ 的特征向量；
(B) $V$ 的列是 $A^{\top} A$ 的特征向量；
(C) $A A^{\top}$ 与 $A^{\top} A$ 的特征值都是实数且为正数；
(D) $A A^{\top}$ 与 $A^{\top} A$ 有相同的正特征值集合。

正确选项为 (C)：$A A^{\top}$ 与 $A^{\top} A$ 的特征值均非负，但零特征值可能出现
（例如零矩阵的特征值全为 $0$），故不能断言所有特征值都严格为正。(A)、(B)、(D) 在
(SVD 约定 $U$、$V$ 为正交或酉矩阵的前提下) 为真。本命题实质断言 (C) 为假：
存在 $m \times n$ 实矩阵 $A$ 使 $A A^{\top}$ 有并非严格为正的实特征值
（取 $m = n = 1$、$A = 0$ 即可，特征值为 $0$）。
-/

/-- 1-2：断言 (C) 为假（带显式 SVD 的零矩阵有非正特征值 `0`）；
同时证明在任意 SVD 下 (A)、(B)、(D) 均成立。 -/
abbrev p1_2_stmt : Prop :=
  (∃ (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ),
    IsSVD A U S V ∧ IsEigenvalue (A * Aᵀ) μ ∧ ¬ 0 < μ) ∧
  (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ),
    IsSVD A U S V →
      (∀ i : Fin m, ∃ μ : ℝ, (A * Aᵀ) *ᵥ U.col i = μ • U.col i) ∧
      (∀ j : Fin n, ∃ μ : ℝ, (Aᵀ * A) *ᵥ V.col j = μ • V.col j) ∧
      (∀ μ : ℝ, 0 < μ → (IsEigenvalue (A * Aᵀ) μ ↔ IsEigenvalue (Aᵀ * A) μ)))

end

end awesome_exams.ma103.final.y2024_spring.p1_2
