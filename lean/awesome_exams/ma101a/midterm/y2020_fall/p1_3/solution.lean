module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_3.statement

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_3

public section

/-- 第 1-3 题（判断题，结论为真）：存在实数列 `a : ℕ → ℝ`，使得每个实数都是 `a` 的
极限点。

构造：取满射 `e : ℕ → ℚ`，令 `a n = (e (Nat.unpair n).2 : ℝ)`。对任意 `x : ℝ`、
`ε > 0` 与 `N : ℕ`，由有理数在实数中的稠密性取 `q : ℚ` 使 `|x - q| < ε`，再取
`m` 使 `e m = q`。令 `n = Nat.pair N m`，则 `n ≥ N` 且 `a n = q`，故
`|a n - x| < ε`。 -/
theorem p1_3 : p1_3_stmt := by
  -- 取一个满射 `e : ℕ → ℚ`。
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  -- 令 `a n` 为 `e` 在 `n` 的第二分量的值（按实数解释）。
  refine ⟨fun n : ℕ => (e (Nat.unpair n).2 : ℝ), ?_⟩
  intro x ε hε N
  -- 由有理数稠密性，取有理数 `q` 逼近 `x`。
  obtain ⟨q, hq⟩ := exists_rat_near x hε
  -- 由 `e` 满射，取 `m` 使 `e m = q`。
  obtain ⟨m, hm⟩ := he q
  -- 取下标 `n = Nat.pair N m`，它不小于 `N` 且 `a n = q`。
  refine ⟨Nat.pair N m, Nat.left_le_pair N m, ?_⟩
  have hunpair : (Nat.unpair (Nat.pair N m)).2 = m := by
    rw [Nat.unpair_pair]
  dsimp only
  rw [hunpair, hm]
  rwa [abs_sub_comm]

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_3
