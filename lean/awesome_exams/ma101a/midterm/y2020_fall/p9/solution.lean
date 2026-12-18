module

public import awesome_exams.ma101a.midterm.y2020_fall.p9.statement
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p9

public section

/-- 第 9 题：闭区间上的连续函数一致连续（Heine–Cantor）。
`isCompact_Icc` 给出 `[a,b]` 紧，`IsCompact.uniformContinuousOn_of_continuous`
即有限覆盖论证的标准形式。 -/
theorem p9 : p9_stmt := by
  intro a b f h
  exact (CompactIccSpace.isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous h

end

end awesome_exams.ma101a.midterm.y2020_fall.p9
