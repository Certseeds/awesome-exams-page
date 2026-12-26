module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_5

open scoped Matrix InnerProductSpace

@[expose] public section

/-!
# 2020 线性代数期中 单选题 1-(5)

问四个陈述中**不正确**的是哪一个，正确选项为 (C)。
- (A) 正确：矩阵的秩等于其列空间的维数；
- (B) 正确：两两正交且非零的向量组线性无关；
- (C) 错误：上三角且平方为零的方阵未必为零矩阵（反例 `!![0, 1; 0, 0]`）；
- (D) 正确：若 `A * B` 可逆（`IsUnit`），则 `A` 与 `B` 均可逆。

下面以四项合取完整刻画“(A)(B)(D) 为真而 (C) 为假”，从而不正确的选项恰为 (C)。
-/

/-- 1-(5) 题：正确选项为 (C)，即 (A)、(B)、(D) 为真而 (C) 为假。 -/
abbrev p1_5_stmt : Prop :=
  (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      Matrix.rank A = Module.finrank ℝ (Submodule.span ℝ (Set.range A.col))) ∧
    (∀ (m n : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i, v i ≠ 0) →
      (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) →
      LinearIndependent ℝ v) ∧
    (¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j : Fin n, j.val < i.val → A i j = 0) → A * A = 0 → A = 0) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
      IsUnit (A * B) → IsUnit A ∧ IsUnit B)

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_5
