module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_2.defs
public import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_2

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-2 题

对 $n=2$ 中的右半平面 $E=\{(x, y): x>0\}$，写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $E^{\prime}$ 是导集（聚点集），对应 Mathlib 的 `derivedSet E`（`AccPt` 去心邻域聚点），
其余依次为内部 `interior E`、闭包 `closure E`、边界 `frontier E`。

参考结果：内部为 $E$，导集与闭包均为闭右半平面 $\{x\ge 0\}$，边界为 $y$ 轴 $\{x=0\}$。
-/

/-- 1-2：右半平面的内部、导集（聚点集 `derivedSet`）、闭包与边界。 -/
abbrev p1_2_stmt : Prop :=
  interior E = E ∧
  derivedSet E = {p : ℝ × ℝ | 0 ≤ p.1} ∧
  closure E = {p : ℝ × ℝ | 0 ≤ p.1} ∧
  frontier E = {p : ℝ × ℝ | p.1 = 0}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_2
