module

public import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep (for `open Filter Topology MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第三大题

题面：证明方程 `x^5 + 2x - 100 = 0` 有且仅有一个实根。

证明要点：令 `f(x) = x^5 + 2x - 100`。
存在性：`f(2) = -64 < 0`，`f(3) = 149 > 0`，由介值定理在 `(2, 3)` 内有根。
唯一性：`f'(x) = 5x^4 + 2 > 0` 处处成立，`f` 严格单调递增，故根唯一。
命题即“存在唯一实根”。
-/

/-- 第三大题：方程 `x^5 + 2x - 100 = 0` 恰有一个实根。 -/
abbrev p3_stmt : Prop :=
  ∃! x : ℝ, x ^ 5 + 2 * x - 100 = 0

end

end awesome_exams.ma117.midterm.y2022_fall.p3
