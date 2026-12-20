module

public import awesome_exams.ma103.final.y2023_fall.p2_2.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_2

open scoped Matrix

@[expose] public section

/-- 第 2-2 题：矩阵 $A$ 的奇异值恰为 $\sqrt{5}$ 与 $\sqrt{7}$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ s : ℝ, IsSingularValue matA s ↔ s = Real.sqrt 5 ∨ s = Real.sqrt 7

end

end awesome_exams.ma103.final.y2023_fall.p2_2
