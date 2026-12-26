module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p8

@[expose] public section

/-!
# 2025 秋 MA117 期中 第八大题

题面：方程 $x^5 - 5x + k = 0$ 有三个互不相同的实根，求 $k$ 的取值范围。

答案：$-4 < k < 4$。

建模与核验：
- 记 $P(x) = x^5 - 5x + k$，$P'(x) = 5(x^4 - 1)$，临界点为 $x = \pm 1$。
  $P$ 在 $(-\infty, -1)$ 与 $(1, +\infty)$ 严格递增，在 $(-1, 1)$ 严格递减；
  局部极大值 $P(-1) = 4 + k$，局部极小值 $P(1) = -4 + k$。
- 有三个互异实根当且仅当 $P(-1) > 0 > P(1)$，即 $-4 < k < 4$
  （充分性用介值定理与单调性；必要性用单调区间与 Rolle 定理）。
-/

/-- 第八大题给定的方程 `x^5 - 5x + k = 0`。 -/
def P8 (k : ℝ) (x : ℝ) : Prop :=
  x ^ 5 - 5 * x + k = 0

/-- 第八大题：方程 `x^5 - 5x + k = 0` 有三个互异实根当且仅当 `-4 < k < 4`。 -/
abbrev p8_stmt : Prop :=
  ∀ k : ℝ,
    (∃ a b c : ℝ, a < b ∧ b < c ∧ P8 k a ∧ P8 k b ∧ P8 k c) ↔ (-4 < k ∧ k < 4)

end

end awesome_exams.ma117.midterm.y2025_fall.p8
