module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_2

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 1-2 题

题面：方程 `x^3 = 2 x^2 + 3 x - 3` 有多少个实根？
选项：(A) `0`，(B) `1`，(C) `2`，(D) `3`。

答案：(D) `3`。

建模要点：将“恰有三个实根”写成存在三个互异实数 `a < b < c`，
它们均为方程的根，且方程的每个实根都等于 `a`、`b`、`c` 之一。
数值上三个根分居 `(-2, -1)`、`(0, 1)`、`(1, 3)`：
令 `P(x) = x^3 - 2 x^2 - 3 x + 3`，有
`P(-2) = -7 < 0 < P(-1) = 3`，`P(0) = 3 > 0 > P(1) = -1`，
`P(1) = -1 < 0 < P(3) = 3`，由介值定理三个开区间各至少有一根；
再由三次多项式至多有三个根即得恰有三个互异实根。
-/

/-- 第 1-2 题：方程 `x^3 = 2 x^2 + 3 x - 3` 恰有三个互异实根。 -/
abbrev p1_2_stmt : Prop :=
  ∃ a b c : ℝ,
    a < b ∧ b < c ∧
    a ^ 3 = 2 * a ^ 2 + 3 * a - 3 ∧
    b ^ 3 = 2 * b ^ 2 + 3 * b - 3 ∧
    c ^ 3 = 2 * c ^ 2 + 3 * c - 3 ∧
    ∀ x : ℝ, x ^ 3 = 2 * x ^ 2 + 3 * x - 3 → x = a ∨ x = b ∨ x = c

end

end awesome_exams.ma117.midterm.y2024_fall.p1_2
