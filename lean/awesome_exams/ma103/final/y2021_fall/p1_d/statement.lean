module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_d

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-d 题

题面：若内积空间中的向量 `x, y, z` 满足 `⟪x, y⟫ = ⟪x, z⟫`，则 `y = z`。

判断：假。该条件只说明 `y - z` 与 `x` 正交，维数至少为 `2` 时不能推出 `y = z`。
反例：在标准实内积空间 `ℝ²` 中取 `x = (1, 0)`、`y = (0, 1)`、`z = (0, 0)`，
则 `⟪x, y⟫ = 0 = ⟪x, z⟫`，但 `y ≠ z`。
-/

/-- 第 1-d 题的反例存在性：存在实二维标准内积空间中的向量 `x, y, z`，使
`⟪x, y⟫ = ⟪x, z⟫` 但 `y ≠ z`。 -/
abbrev p1_d_stmt : Prop :=
  ∃ x y z : EuclideanSpace ℝ (Fin 2),
    inner ℝ x y = inner ℝ x z ∧ y ≠ z

end

end awesome_exams.ma103.final.y2021_fall.p1_d
