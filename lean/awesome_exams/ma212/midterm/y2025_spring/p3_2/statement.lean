module

public import awesome_exams.ma212.midterm.y2025_spring.p3_2.defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_2

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-2

原题面：$E,F$ 互不相容，$P(E)=P_1$、$P(F)=P_2$。重复试验直到 $E,F$ 之一
发生。求样本空间及 $E$ 先于 $F$ 发生的概率。

独立核算与答案：样本空间为
$\{E,F,GE,GF,GGE,GGF,\ldots\}$（$G$ 表示本次 $E,F$ 均未发生）。
各次试验独立时，$E$ 先于 $F$ 的概率为几何级数
$$\sum_{k=0}^\infty (1-P_1-P_2)^k P_1
=\frac{P_1}{P_1+P_2},\qquad 0<P_1,P_2,\ P_1+P_2\le1.$$
-/

/-- 解答题 3-2：几何级数之和为 $P_1/(P_1+P_2)$。 -/
abbrev p3_2_stmt : Prop :=
  ∀ P1 P2 : ℝ, 0 < P1 → 0 < P2 → P1 + P2 ≤ 1 →
    HasSum (fun k : ℕ => geomProb32 P1 P2 k) (P1 / (P1 + P2))

end

end awesome_exams.ma212.midterm.y2025_spring.p3_2
