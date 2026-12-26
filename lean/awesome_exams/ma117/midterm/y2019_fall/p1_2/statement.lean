module

public import awesome_exams.ma117.midterm.y2019_fall.p1_2.defs
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_2

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 1-2 题

题面：`f` 定义在 `(-∞, +∞)` 上，两个局部极小点之间必存在局部极大点。

判断：假（官方答案 FALSE）。按字面没有连续性假设，取反例 `fBad`：
它在 `-1` 与 `0` 处均为局部极小点，
但在开区间 `(-1, 0)` 内不存在局部极大点。
若补充 `f` 连续，则由极值定理（最值定理）命题成立。
-/

/-- 第 1-2 题：存在反例说明两个局部极小点之间可以没有局部极大点。 -/
abbrev p1_2_stmt : Prop :=
  IsLocalMin fBad (-1) ∧
    IsLocalMin fBad 0 ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) 0, ¬ IsLocalMax fBad x

end

end awesome_exams.ma117.midterm.y2019_fall.p1_2
