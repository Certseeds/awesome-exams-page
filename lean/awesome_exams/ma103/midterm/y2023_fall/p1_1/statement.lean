module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_1

@[expose] public section

/-!
# MA103 2023 秋期中 选择题 1-1

题面：`α₁, α₂, α₃` 是矩阵 `A` 的零空间 `N(A)` 的一组基。下列哪组向量也是 `N(A)` 的基？

- (A) `α₁+α₂-α₃, α₁+α₂+5α₃, 4α₁+α₂-2α₃`
- (B) `α₁+2α₂+α₃, 2α₁+α₂+2α₃, α₁+α₂+α₃`
- (C) `α₁+α₂, α₁+α₂+α₃`
- (D) `α₁-α₂, α₂-α₃, α₃-α₁`

正确选项为 (A)：其关于基 `α` 的系数矩阵行列式为 `18 ≠ 0`，
故三个向量线性无关且张成同一零空间 `N(A)`，仍是 `N(A)` 的一组基。

其余选项不是基的原因（记录在注释中，不写入命题）：
- (B) 前两个向量之和等于第三个向量的 `3` 倍（`β₁ + β₂ - 3β₃ = 0`），三者线性相关；
- (C) 只有两个向量，个数小于 `N(A)` 的维数 `3`；
- (D) 三个向量之和为 `0`，线性相关。
-/

/-- 1-1 题（正确选项 A）：(A) 中三个向量线性无关，且张成 `A` 的零空间。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (α : Fin 3 → (Fin n → ℝ)),
    LinearIndependent ℝ α →
    Submodule.span ℝ (Set.range α) = LinearMap.ker (Matrix.mulVecLin A) →
    LinearIndependent ℝ
        (![α 0 + α 1 - α 2, α 0 + α 1 + (5 : ℝ) • α 2,
          (4 : ℝ) • α 0 + α 1 - (2 : ℝ) • α 2] : Fin 3 → (Fin n → ℝ)) ∧
      Submodule.span ℝ
          (Set.range (![α 0 + α 1 - α 2, α 0 + α 1 + (5 : ℝ) • α 2,
            (4 : ℝ) • α 0 + α 1 - (2 : ℝ) • α 2] : Fin 3 → (Fin n → ℝ))) =
        LinearMap.ker (Matrix.mulVecLin A)

end

end awesome_exams.ma103.midterm.y2023_fall.p1_1
