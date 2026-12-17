module

public import awesome_exams.ma111.midterm.y2020_spring.p2_2.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_2

@[expose] public section

/-- 第 2 题 (2-2)（判断题，答案“对”）：对任意域 `K` 与任意 `n : ℕ`，
令 $V = K[X]_{\le n}$ 为次数不超过 $n$ 的多项式空间，
则线性变换 $A : V \to V,\ P(X) \longmapsto P''(X) X$
（$P''$ 为 $P$ 的二阶导数，即 `A K n P = X * P''`）是幂零变换：
存在正整数 `k` 使得 `A^k = 0`（`A` 的 `k` 次复合为零变换）。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ), ∃ k : ℕ, 0 < k ∧ (A K n) ^ k = 0

end

end awesome_exams.ma111.midterm.y2020_spring.p2_2
