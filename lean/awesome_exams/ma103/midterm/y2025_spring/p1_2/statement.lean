module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Finset.Attr

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_2

@[expose] public section

/-!
# MA103 2025 春期中 选择题 1-2

题面：下列 `ℝ³` 的哪个子集是子空间？
- (A) `V1 = {x | x₁ + x₂ + x₃ = 1}`（仿射平面，不含零向量，不是子空间）；
- (B) `V2 = {x | x₁² + x₂² - x₃² = 0}`（二次锥面，对加法不封闭：
  `(1,0,1) + (0,1,1) = (1,1,2)` 不满足方程，不是子空间）；
- (C) `V3 = {x | x₁ + x₂ + x₃ = 0}`（过原点的平面，**是子空间**）；
- (D) `V4 = {x | x₁ ≥ 0, x₂ ≥ 0}`（原卷标号被 OCR 误识为 `(B)`，应为 `(D)`；
  对负标量 `-1` 不封闭，不是子空间）。

正确选项为 (C)。下面以“能否作为 `ℝ³` 子空间的承载集合”的四元合取精确刻画。
-/

/-- 选项 (A) 对应的集合 `V1`。 -/
def V1set : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 1}

/-- 选项 (B) 对应的集合 `V2`。 -/
def V2set : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 = 0}

/-- 选项 (C) 对应的集合 `V3`。 -/
def V3set : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0}

/-- 选项 (D) 对应的集合 `V4`。 -/
def V4set : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- 1-2 题（正确选项 C）：`V3` 是某子空间的承载集合，而 `V1`、`V2`、`V4` 均不是。 -/
abbrev p1_2_stmt : Prop :=
  (∃ W : Submodule ℝ (Fin 3 → ℝ), (↑W : Set (Fin 3 → ℝ)) = V3set) ∧
    (¬ ∃ W : Submodule ℝ (Fin 3 → ℝ), (↑W : Set (Fin 3 → ℝ)) = V1set) ∧
    (¬ ∃ W : Submodule ℝ (Fin 3 → ℝ), (↑W : Set (Fin 3 → ℝ)) = V2set) ∧
    (¬ ∃ W : Submodule ℝ (Fin 3 → ℝ), (↑W : Set (Fin 3 → ℝ)) = V4set)

end

end awesome_exams.ma103.midterm.y2025_spring.p1_2
