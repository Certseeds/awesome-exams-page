module

public import awesome_exams.ma103.final.y2023_fall.p2_4.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_4

@[expose] public section

/-- 第 2-4 题：$x_{100}$ 的精确值
$\frac{1}{2\sqrt{2}}\big((1+\sqrt{2})^{100} - (1-\sqrt{2})^{100}\big)$。 -/
abbrev p2_4_stmt : Prop :=
  seq 100 =
    (1 / (2 * Real.sqrt 2)) *
      ((1 + Real.sqrt 2) ^ 100 - (1 - Real.sqrt 2) ^ 100)

end

end awesome_exams.ma103.final.y2023_fall.p2_4
