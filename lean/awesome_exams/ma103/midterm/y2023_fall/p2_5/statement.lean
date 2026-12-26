module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_5

open scoped Matrix

@[expose] public section

/-!
# MA103 2023 秋期中 填空题 2-5

平面 `H = { (x₁, x₂, x₃) | x₁ + 2x₂ + x₃ = 0 }` 与单位向量正交的条件。
-/

/-- 2-5 题：与 `H` 正交的单位向量恰为 `±(1/√6) • (1, 2, 1)`。 -/
abbrev p2_5_stmt : Prop :=
  ∀ u : Fin 3 → ℝ,
    ((∑ i : Fin 3, (u i) ^ 2) = 1 ∧
      (∀ v : Fin 3 → ℝ, v 0 + 2 * v 1 + v 2 = 0 →
        (∑ i : Fin 3, u i * v i) = 0)) ↔
      (u = (Real.sqrt 6)⁻¹ • ![1, 2, 1] ∨
        u = (-(Real.sqrt 6)⁻¹) • ![1, 2, 1])

end

end awesome_exams.ma103.midterm.y2023_fall.p2_5
