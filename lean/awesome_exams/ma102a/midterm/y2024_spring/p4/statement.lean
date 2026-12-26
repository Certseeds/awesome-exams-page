module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p4

@[expose] public section

/-!
# MA102a 2024 春 期中 第四题

题面：

设 $C_{i} \in R^{n}$, ($i=1,2, \cdots, m$)均为紧致集($m$ 为有限正整数), 证明:
这些点集合的并集 $C=\bigcup_{i=1}^{m} C_{i}$ 为紧致集。
-/

/-- 第四题：$\mathbb{R}^n$ 中任意有限正整数 $m$ 个紧致集 $C_i$ 的并集仍为紧致集。 -/
abbrev p4_stmt : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ (C : Fin m → Set (Fin n → ℝ)),
    (∀ i, IsCompact (C i)) → IsCompact (⋃ i : Fin m, C i)

end

end awesome_exams.ma102a.midterm.y2024_spring.p4
