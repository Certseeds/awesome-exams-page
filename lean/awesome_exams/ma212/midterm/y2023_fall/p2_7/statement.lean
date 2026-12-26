module

public import awesome_exams.ma212.midterm.y2023_fall.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_7

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-7

原题面：某考试 60 分及格。学生 $A$ 成绩 $N(65,a^2)$，
学生 $B$ 成绩 $N(60+a,10^2)$。若 $A$ 及格概率不低于 $B$，
求 $a$ 的范围。

独立核算与答案：$P(A\ge60)=\Phi(5/a)$，
$P(B\ge60)=\Phi(a/10)$。由 $\Phi$ 严格递增，
$\Phi(5/a)\ge\Phi(a/10)\iff 5/a\ge a/10\iff a^2\le50$，
结合 $a>0$ 得 $0<a\le5\sqrt2$。
-/

/-- 填空题 2-7：$A$ 及格概率不低于 $B$ 当且仅当 $0<a\le5\sqrt2$。 -/
abbrev p2_7_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    (((scoreA27 a).real (Set.Ici (60 : ℝ)) ≥
        (scoreB27 a).real (Set.Ici (60 : ℝ))) ↔
      a ≤ 5 * Real.sqrt 2)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_7
