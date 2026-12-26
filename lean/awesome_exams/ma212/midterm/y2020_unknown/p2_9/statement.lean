module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_9.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_9

open MeasureTheory
open scoped unitInterval

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-9

原题面：设 $X$ 与 $Y$ 分别服从二项分布 $X\sim b(n,p)$、$Y\sim b(m,p)$
且相互独立，则 $X+Y$ 的分布为 $X+Y\sim\underline{\quad\quad\quad}$。

答案：$b(n+m,p)$。$n$ 次独立伯努利试验的成功次数与独立的 $m$ 次
同参数伯努利试验成功次数之和，等于 $n+m$ 次同参数试验的成功次数，
故 $X+Y\sim b(n+m,p)$。
-/

/-- 填空题 2-9：独立 $X\sim b(n,p)$、$Y\sim b(m,p)$ 时
$X+Y\sim b(n+m,p)$。 -/
abbrev p2_9_stmt : Prop :=
  ∀ (n m : ℕ) (p : I),
    sumBinomialLaw29 n m p = ProbabilityTheory.binomial (n + m) p

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_9
