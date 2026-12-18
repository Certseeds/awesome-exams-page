module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_3

@[expose] public section

/-- 第 1-3 题（判断题）的正确结论：存在实数列 `a : ℕ → ℝ`，使得每个实数都是 `a` 的
极限点。其中“`x` 是 `a` 的极限点”按 `IsLimitPoint` 的 `ε`-`N` 定义：
对任意 `ε > 0` 与任意 `N : ℕ`，存在 `n ≥ N` 使 `|a n - x| < ε`；即每个实数都是
该数列某个子列的极限（聚点）。

该命题为真：可取枚举全体有理数的数列（每个有理数出现无穷多次），由于有理数在实数中
稠密，任意实数都是其极限点。 -/
abbrev p1_3_stmt : Prop :=
  ∃ a : ℕ → ℝ, EveryRealIsLimitPoint a

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_3
