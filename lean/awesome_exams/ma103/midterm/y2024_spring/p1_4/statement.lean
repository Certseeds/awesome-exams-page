module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_4

@[expose] public section

/-!
# MA103 2024 春期中 选择题 1-4

题面：设 `u, v ∈ ℝ³`，`λ ∈ ℝ`，下列哪项陈述是错误的？
- (A) 若 `u, v` 为非零向量且 `uᵀ v = 0`，则 `u, v` 线性无关；
- (B) 若 `u + v` 与 `u - v` 正交，则 `‖u‖ = ‖v‖`；
- (C) `uᵀ v = 0` 当且仅当 `u = 0` 或 `v = 0`；
- (D) `λ • v = 0` 当且仅当 `v = 0` 或 `λ = 0`。

正确选项为 (C)，即 (C) 为错误断言。
取正交非零向量 `u = (1,0,0)`、`v = (0,1,0)` 即可否定 (C)。
下面以四项合取完整刻画“(A)(B)(D) 为真而 (C) 为假”。
-/

/-- 1-4 题（选错误项 C）：(A)、(B)、(D) 为真而 (C) 的全称命题为假。 -/
abbrev p1_4_stmt : Prop :=
  (∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
      (∑ i : Fin 3, u i * v i) = 0 →
      LinearIndependent ℝ (![u, v] : Fin 2 → (Fin 3 → ℝ))) ∧
    (∀ u v : Fin 3 → ℝ,
      (∑ i : Fin 3, (u i + v i) * (u i - v i)) = 0 →
      (∑ i : Fin 3, (u i) ^ 2) = ∑ i : Fin 3, (v i) ^ 2) ∧
    (¬ ∀ u v : Fin 3 → ℝ,
      (∑ i : Fin 3, u i * v i) = 0 ↔ (u = 0 ∨ v = 0)) ∧
    (∀ (lam : ℝ) (v : Fin 3 → ℝ), lam • v = 0 ↔ lam = 0 ∨ v = 0)

end

end awesome_exams.ma103.midterm.y2024_spring.p1_4
