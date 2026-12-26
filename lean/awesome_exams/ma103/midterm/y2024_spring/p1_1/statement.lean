module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# MA103 2024 春期中 选择题 1-1

题面：`α₁ = (2,3,1)ᵀ`，`α₂ = (1,-1,2)ᵀ`，`α₃ = (7,3,c)ᵀ`。
若三者线性相关，求 `c`。
- (A) `5`；(B) `6`；(C) `7`；(D) `8`。

正确选项为 (D)：`c = 8`。以 `α₁, α₂, α₃` 为行组成的三阶矩阵
行列式为 `5 * (8 - c)`，零点为 `c = 8`，故线性相关当且仅当 `c = 8`。
-/

/-- 1-1 题（正确选项 D）：`α₁, α₂, α₃` 线性相关当且仅当 `c = 8`。 -/
abbrev p1_1_stmt : Prop :=
  ∀ c : ℝ,
    (¬ LinearIndependent ℝ
      (![![2, 3, 1], ![1, -1, 2], ![7, 3, c]] : Fin 3 → (Fin 3 → ℝ))) ↔ c = 8

end

end awesome_exams.ma103.midterm.y2024_spring.p1_1
