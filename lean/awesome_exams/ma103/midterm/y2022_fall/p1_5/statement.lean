module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_5

@[expose] public section

/-!
# 2022 秋 线性代数 期中 选择题 1-(5)

题面：`u, v` 为 `ℝ³` 中的单位向量，若 `u + 2v` 与 `5u - 4v` 正交，
则 `u` 与 `v` 的夹角 `α` 是多少？

正确选项为 (C)：`α = π/3`。
展开内积得 `5‖u‖² - 8‖v‖² + (-4 + 10)⟪u, v⟫ = 5 - 8 + 6⟪u, v⟫ = -3 + 6⟪u, v⟫ = 0`，
故 `⟪u, v⟫ = 1/2`。夹角余弦 `cos α = ⟪u, v⟫ / (‖u‖ * ‖v‖) = 1/2`，
又夹角 `α ∈ [0, π]`（即 `arccos` 的值域），故 `α = π/3`。
其余选项 `π/6`、`π/4`、`3π/4` 的余弦值分别为 `√3/2`、`√2/2`、`-√2/2`，均不符合。
-/

/-- 1-(5) 题（正确选项 C）：单位向量 `u, v` 满足 `u + 2v` 与 `5u - 4v` 正交时，
其夹角 `arccos (⟪u, v⟫ / (‖u‖ * ‖v‖))` 等于 `π / 3`。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (u v : EuclideanSpace ℝ (Fin 3)),
    ‖u‖ = 1 → ‖v‖ = 1 →
      inner ℝ (u + (2 : ℝ) • v) ((5 : ℝ) • u - (4 : ℝ) • v) = 0 →
        Real.arccos (inner ℝ u v / (‖u‖ * ‖v‖)) = Real.pi / 3

end

end awesome_exams.ma103.midterm.y2022_fall.p1_5
