module

public import awesome_exams.ma103.midterm.y2025_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p6

@[expose] public section

/-!
# MA103 2025 春期中 第六大题

用题面给定的四组数据通过最小二乘法估计 Hooke 定律 `y = c * x + d` 的参数。
残差平方和 `S(c, d)` 存在唯一的全局最小点 `(c, d) = (-51/70, 41/8)`，
故弹簧常数的最小二乘估计值为 `c = -51/70`。
-/

/-- `S(c, d)` 在 `(c', d')` 处取得全局最小值当且仅当 `c' = -51/70` 且 `d' = 41/8`。 -/
abbrev p6_stmt : Prop :=
  ∀ c d : ℝ, (∀ c' d' : ℝ, S c d ≤ S c' d') ↔ (c = -51 / 70 ∧ d = 41 / 8)

end

end awesome_exams.ma103.midterm.y2025_spring.p6
