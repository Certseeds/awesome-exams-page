module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

open Filter Topology

namespace awesome_exams.ma117.midterm.y2020_fall.p3

@[expose] public section

/-!
# 2020 秋 MA117 期中 第三大题（求极限，不用洛必达法则）
-/

/-- 第 3-1 题：`lim_{x → +∞} (√(3+x) - √(x+1))/(x² + x - 2) = 0`。 -/
abbrev p3_1_stmt : Prop :=
  Tendsto (fun x : ℝ => (Real.sqrt (3 + x) - Real.sqrt (x + 1)) / (x ^ 2 + x - 2))
    atTop (𝓝 0)

/-- 第 3-2 题：`lim_{x → 0} (cos x - sec²x)/(x * sin x) = -3/2`，其中 `sec²x` 写作 `1/(cos x)^2`。 -/
abbrev p3_2_stmt : Prop :=
  Tendsto (fun x : ℝ => (Real.cos x - 1 / (Real.cos x) ^ 2) / (x * Real.sin x))
    (𝓝[≠] 0) (𝓝 (-3 / 2))

end

end awesome_exams.ma117.midterm.y2020_fall.p3
