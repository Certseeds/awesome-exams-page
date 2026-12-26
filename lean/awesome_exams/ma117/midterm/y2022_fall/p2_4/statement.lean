module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_4

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 2-4 题

题面：求极限 `lim_{x→0} x tan x / (1 - cos x)`。

答案：`2`。
建模要点：`x tan x ~ x²`，`1 - cos x ~ x²/2`，比值趋于 `2`；
使用去心邻域滤子 `𝓝[≠] 0` 避免 `0/0`。
-/

/-- 第 2-4 题：极限为 `2`。 -/
abbrev p2_4_stmt : Prop :=
  Filter.Tendsto
    (fun x : ℝ => x * Real.tan x / (1 - Real.cos x))
    (𝓝[≠] (0 : ℝ)) (𝓝 2)

end

end awesome_exams.ma117.midterm.y2022_fall.p2_4
