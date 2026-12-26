module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_3.defs
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_3

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-3 题

对 $n=2$ 中的整数格点集 $E=\{(x, y)\mid x\in\mathbb{Z}, y\in\mathbb{Z}\}$，写出
$E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $E^{\prime}$ 是导集（聚点集），对应 Mathlib 的 `derivedSet E`（`AccPt` 去心邻域聚点），
其余依次为内部 `interior E`、闭包 `closure E`、边界 `frontier E`。

参考结果：内部与导集均为空集 $\varnothing$，闭包与边界均等于 $E$ 本身。
-/

/-- 1-3：整数格点集的内部、导集（聚点集 `derivedSet`）、闭包与边界。 -/
abbrev p1_3_stmt : Prop :=
  interior E = ∅ ∧
  derivedSet E = ∅ ∧
  closure E = E ∧
  frontier E = E

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_3
