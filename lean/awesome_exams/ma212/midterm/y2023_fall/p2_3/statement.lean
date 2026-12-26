module

public import awesome_exams.ma212.midterm.y2023_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-3

原题面：从 3 个红球、2 个黑球、1 个白球中不放回地任取 2 个球，
则 2 个球均为红球的概率为 $\underline{\quad\quad\quad}$。

独立核算与答案：不放回取 2 球共有 $\binom62=15$ 种等可能组合，
全红组合有 $\binom32=3$ 种，故概率为 $3/15=1/5$。
-/

/-- 填空题 2-3：不放回取两球、两球均红的概率为 $1/5$。 -/
abbrev p2_3_stmt : Prop :=
  IsProbabilityMeasure drawMeasure23 ∧
  drawMeasure23.real distinctDraw23 ≠ 0 ∧
  drawMeasure23.real (bothRed23 ∩ distinctDraw23) /
    drawMeasure23.real distinctDraw23 = 1 / 5

end

end awesome_exams.ma212.midterm.y2023_fall.p2_3
