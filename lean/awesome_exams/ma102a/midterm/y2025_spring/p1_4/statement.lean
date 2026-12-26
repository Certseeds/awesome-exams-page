module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_4.defs
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_4

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-4 题

对 $n=3$ 中的闭实心双锥 $E=\{(x, y, z)\mid z^2\ge x^2+y^2\}$，写出
$E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $E^{\prime}$ 是导集（聚点集），对应 Mathlib 的 `derivedSet E`（`AccPt` 去心邻域聚点），
其余依次为内部 `interior E`、闭包 `closure E`、边界 `frontier E`。

参考结果：内部为 $\{z^2>x^2+y^2\}$，导集与闭包均为 $E$，边界为锥面 $\{z^2=x^2+y^2\}$。
-/

/-- 1-4：闭实心双锥的内部、导集（聚点集 `derivedSet`）、闭包与边界。 -/
abbrev p1_4_stmt : Prop :=
  interior E = {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 > p.1 ^ 2 + p.2.1 ^ 2} ∧
  derivedSet E = E ∧
  closure E = E ∧
  frontier E = {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_4
