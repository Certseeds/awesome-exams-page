module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_2

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 1-2 题

题面：若 `lim_{x → ∞} ((x² + 1)/(x + 1) - a*x - b) = 1/2`，求 `a, b`。

答案：A（`a = 1, b = -3/2`）。
由 `(x² + 1)/(x + 1) = x - 1 + 2/(x + 1)` 知 `(x²+1)/(x+1) - a*x - b = (1-a)*x - (1+b) + 2/(x+1)`。
极限存在（有限）当且仅当 `a = 1`，此时极限为 `-1 - b = 1/2`，故 `b = -3/2`。
-/

/-- 第 1-2 题：极限为 `1/2` 当且仅当 `a = 1` 且 `b = -3/2`。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a b : ℝ,
    Filter.Tendsto (fun x : ℝ => (x ^ 2 + 1) / (x + 1) - a * x - b)
      Filter.atTop (nhds (1 / 2)) ↔ (a = 1 ∧ b = -3 / 2)

end

end awesome_exams.ma117.midterm.y2020_fall.p1_2
