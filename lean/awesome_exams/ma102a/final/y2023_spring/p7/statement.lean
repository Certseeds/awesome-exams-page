module

public import awesome_exams.ma102a.final.y2023_spring.p7.defs
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p7

@[expose] public section

/-!
# MA102a 2023 春 期末 第 7 题

原题面：设 $E\subset\mathbb{R}^2$ 是平面上有界点集，$E$ 由至多可数个点构成。
证明：若 $E$ 的导集 $E'$ 为有限集，则 $E$ 是零面积集。

形式化约定：

- “有界”为 `Bornology.IsBounded E`，“至多可数”为 `E.Countable`；
- 导集为 Mathlib `derivedSet E`（聚点集），有限集为 `.Finite`；
- “零面积集”采用 `ZeroArea E` 的有限闭矩形覆盖定义（见 `defs.lean`）。
-/

/-- 第 7 题：有界至多可数集若导集有限，则是零面积集。 -/
abbrev p7_stmt : Prop :=
  ∀ E : Set P2,
    Bornology.IsBounded E → E.Countable → (derivedSet E).Finite → ZeroArea E

end

end awesome_exams.ma102a.final.y2023_spring.p7
