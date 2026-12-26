module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_1.defs
public import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-1 题

对 $n=2$ 中的单位开圆盘 $E=\{(x, y): x^{2}+y^{2}<1\}$，写出
$E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $E^{\prime}$ 是导集（聚点集），对应 Mathlib 的 `derivedSet E`（`AccPt` 去心邻域聚点），
其余依次为内部 `interior E`、闭包 `closure E`、边界 `frontier E`。

参考结果：内部为 $E$，导集与闭包均为闭圆盘 $\{x^2+y^2\le 1\}$，边界为单位圆周
$\{x^2+y^2=1\}$。
-/

/-- 1-1：单位开圆盘的内部、导集（聚点集 `derivedSet`）、闭包与边界。 -/
abbrev p1_1_stmt : Prop :=
  interior E = E ∧
  derivedSet E = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
  closure E = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
  frontier E = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_1
