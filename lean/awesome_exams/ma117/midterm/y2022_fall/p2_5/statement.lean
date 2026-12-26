module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 2-5 题

题面：设 `f(x) = tan x`，则 `f^{(4)}(0) = ?`

答案：`0`。
建模要点：`tan` 为奇函数，逐次求导得 `tan'` 偶、`tan''` 奇、`tan'''` 偶、`tan''''` 奇，
奇函数在 `0` 处（若可导）取值为 `0`；也可直接计算。
用 `iteratedDeriv 4 Real.tan 0 = 0` 陈述。
-/

/-- 第 2-5 题：`tan` 的四阶导数在 `0` 处为 `0`。 -/
abbrev p2_5_stmt : Prop :=
  iteratedDeriv 4 Real.tan (0 : ℝ) = 0

end

end awesome_exams.ma117.midterm.y2022_fall.p2_5
