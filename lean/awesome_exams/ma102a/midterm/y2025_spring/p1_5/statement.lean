module

public import awesome_exams.ma102a.midterm.y2025_spring.p1_5.defs
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_5

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-5 题

题面：$E=\{(x_{1}, x_{2}, \ldots, x_{n}): x_{1} x_{2} \ldots x_{n}=0\}$，
写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$（按 $n \ge 2$ 作答）。

参考结果（$n \ge 2$）：
- 内部为 $\varnothing$：任意开球内都有所有坐标均非零的点（给每个零坐标一个足够小的非零偏移）；
- 导集为 $E$：每一点都是聚点（若 $x\in E$ 有第 $i$ 个坐标为 $0$，保持第 $i$ 个坐标为 $0$ 不动，
  沿另一非零下标 $k\ne i$ 的坐标偏移任意小的非零量 $t$（$n\ge2$ 保证存在），得到不同点且仍属于 $E$）；
- 闭包为 $E$：乘积连续函数取 $0$ 水平集，是闭集；
- 边界为 $E$（由 $\partial E = \bar{E} \setminus E^0 = E \setminus \varnothing = E$）。
-/

/-- 1-5：$n \ge 2$ 时坐标超平面之并的内部为空、导集/闭包/边界均为自身。 -/
abbrev p1_5_stmt : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    interior (E n) = ∅ ∧
    derivedSet (E n) = E n ∧
    closure (E n) = E n ∧
    frontier (E n) = E n

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_5
