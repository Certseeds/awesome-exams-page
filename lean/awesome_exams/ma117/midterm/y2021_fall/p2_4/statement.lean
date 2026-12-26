module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 2-4 题

题面：`lim_{n → ∞} (1^5 / n^6 + 2^5 / n^6 + ⋯ + (n - 1)^5 / n^6)`。

答案：`1 / 6`。
建模要点：最后一项分子为 `(n - 1)^5`，故求和指标 `k` 取 `Finset.range n`
（即 `k = 0, 1, …, n - 1`，`k = 0` 项为 0 不影响和值），分母统一为 `n^6`。
-/

/-- 第 2-4 题：五次幂和与 `n^6` 之比的极限为 `1 / 6`。 -/
abbrev p2_4_stmt : Prop :=
  Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (k : ℝ) ^ 5) / (n : ℝ) ^ 6)
    Filter.atTop (𝓝 (1 / 6))

end

end awesome_exams.ma117.midterm.y2021_fall.p2_4
