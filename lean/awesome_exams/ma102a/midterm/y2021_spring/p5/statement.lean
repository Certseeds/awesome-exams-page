module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.EReal.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p5

@[expose] public section

/-- 第 5-1 题：设 $F$ 为非空闭集，$G$ 为非空开集，证明 $F \setminus G$ 为闭集。
这里 $\mathbb{R}^n$ 建模为带逐点积拓扑的 `Fin n → ℝ`。 -/
abbrev p5_1_stmt : Prop :=
  ∀ (n : ℕ) (F G : Set (Fin n → ℝ)), F.Nonempty → IsClosed F →
    G.Nonempty → IsOpen G → IsClosed (F \ G)

/-- 第 5-2 题：设 $F$ 为非空闭集，$G$ 为非空开集，证明 $G \setminus F$ 为开集。 -/
abbrev p5_2_stmt : Prop :=
  ∀ (n : ℕ) (F G : Set (Fin n → ℝ)), F.Nonempty → IsClosed F →
    G.Nonempty → IsOpen G → IsOpen (G \ F)

/-- 第 5 题总命题：`5-1` 与 `5-2` 的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt

end

end awesome_exams.ma102a.midterm.y2021_spring.p5
