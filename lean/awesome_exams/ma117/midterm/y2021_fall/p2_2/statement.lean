module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_2

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 2-2 题

题面：设 `f(x) = x(x + 1)(x + 2) ⋯ (x + n)`，则 `f'(0) = ?`

答案：`n!`。
建模要点：`Finset.range (n + 1)` 对应乘积因子 `k = 0, 1, …, n` 共 `n + 1` 项；
`n = 0` 时退化为 `f(x) = x`，导数为 `1 = 0!`，公式一致。
-/

/-- 第 2-2 题：`∏_{k ∈ range (n+1)} (x + k)` 在 `x = 0` 处的导数为 `n!`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ n : ℕ,
    deriv (fun x : ℝ => ∏ k ∈ Finset.range (n + 1), (x + (k : ℝ))) 0 =
      (Nat.factorial n : ℝ)

end

end awesome_exams.ma117.midterm.y2021_fall.p2_2
