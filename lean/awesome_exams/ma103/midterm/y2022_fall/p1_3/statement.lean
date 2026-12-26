module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_3

@[expose] public section

/-!
# 2022 秋 线性代数 期中 选择题 1-(3)

题面：`β₁, β₂, β₃` 是某矩阵零空间 `N(A)` 的一组基，哪一组也是 `N(A)` 的基？

正确选项为 (A)：`β₁ + β₂, β₂ + β₃, β₃ + β₁`。
从 `![b1, b2, b3]` 到新向量组的组合矩阵为 `[[1, 0, 1], [1, 1, 0], [0, 1, 1]]`，
行列式为 `2 ≠ 0`，故线性无关性保持；且线性组合仍属于零空间 `N(A)`。

其余选项不成立（三组向量均线性相关，不能构成基）：
- (B) 记 `v1 = β₁+β₂, v2 = β₂+β₃, v3 = β₃-β₁`，则 `v1 - v2 + v3 = 0`。
- (C) `(β₁-β₂) + (β₂-β₃) + (β₃-β₁) = 0`。
- (D) 记 `v1 = β₁+2β₂, v2 = 2β₂+3β₃, v3 = 3β₃-β₁`，则 `v1 - v2 + v3 = 0`。
取 `A = 0`（零空间为全空间）且 `βᵢ` 为 `ℝ³` 标准基，即知这三组均非零空间的基。
-/

/-- 1-(3) 题（正确选项 A）：若 `b1, b2, b3` 属于齐次方程组零空间且线性无关，
则组合向量组 `b1 + b2, b2 + b3, b3 + b1` 仍线性无关。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b1 b2 b3 : Fin n → ℝ),
    LinearIndependent ℝ ![b1, b2, b3] →
      (∀ i, Matrix.mulVec A (![b1, b2, b3] i) = 0) →
        LinearIndependent ℝ ![b1 + b2, b2 + b3, b3 + b1]

end

end awesome_exams.ma103.midterm.y2022_fall.p1_3
