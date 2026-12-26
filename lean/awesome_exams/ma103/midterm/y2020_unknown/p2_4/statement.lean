module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_4

open scoped Matrix RealInnerProductSpace

@[expose] public section

/-!
# MA103 2020 期中 第二大题 (4)

设 `u, v` 为 `ℝⁿ` 中的向量，满足 `‖u‖ = 3`、`‖v‖ = 4` 且 `uᵀ v = -3`，求 `‖2u + 3v‖`。

向量建模为 `EuclideanSpace ℝ (Fin n)`，内积 `uᵀ v` 对应 `inner ℝ u v`（即 `⟪u, v⟫_ℝ`）。
平方展开得 `‖2u + 3v‖² = 4 * 9 + 12 * (-3) + 9 * 16 = 144`，故范数为 `12`。
-/

/-- 第二大题 (4)：若 `‖u‖ = 3`、`‖v‖ = 4`、`⟪u, v⟫_ℝ = -3`，则 `‖2u + 3v‖ = 12`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (n : ℕ) (u v : EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 3 → ‖v‖ = 4 → inner ℝ u v = -3 →
      ‖(2 : ℝ) • u + (3 : ℝ) • v‖ = 12

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_4
