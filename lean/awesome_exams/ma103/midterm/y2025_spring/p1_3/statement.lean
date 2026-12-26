module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_3

@[expose] public section

/-!
# MA103 2025 春期中 选择题 1-3

题面：设 `u, v ∈ ℝ⁴`，`λ ∈ ℝ`，下列哪项说法是错误的？
- (A) 若 `u, v` 为非零向量且正交，则 `u, v` 线性无关（真）；
- (B) 平行四边形恒等式 `‖u + v‖² + ‖u - v‖² = 2(‖u‖² + ‖v‖²)`（真）；
- (C) `λ • u = 0 ↔ λ = 0 ∨ u = 0`（真）；
- (D) `uᵀ v = 0 → u = 0 ∨ v = 0`（假，正交非零向量即为反例）。

正确选项为 (D)，即 (D) 为错误断言。下面以四项合取刻画“(A)(B)(C) 为真且 (D) 为假”，
其中 (B) 以内积的坐标平方和形式写出（等价于欧氏范数平方恒等式）。
-/

/-- 1-3 题（选错误项 D）：(A)(B)(C) 为真而 (D) 的全称命题为假。 -/
abbrev p1_3_stmt : Prop :=
  (∀ u v : Fin 4 → ℝ, u ≠ 0 → v ≠ 0 →
      (∑ i : Fin 4, u i * v i) = 0 →
      LinearIndependent ℝ (![u, v] : Fin 2 → (Fin 4 → ℝ))) ∧
    (∀ u v : Fin 4 → ℝ,
      (∑ i : Fin 4, (u i + v i) ^ 2) + (∑ i : Fin 4, (u i - v i) ^ 2) =
        2 * ((∑ i : Fin 4, u i ^ 2) + (∑ i : Fin 4, v i ^ 2))) ∧
    (∀ (lam : ℝ) (u : Fin 4 → ℝ), lam • u = 0 ↔ lam = 0 ∨ u = 0) ∧
    (¬ ∀ u v : Fin 4 → ℝ, (∑ i : Fin 4, u i * v i) = 0 → u = 0 ∨ v = 0)

end

end awesome_exams.ma103.midterm.y2025_spring.p1_3
