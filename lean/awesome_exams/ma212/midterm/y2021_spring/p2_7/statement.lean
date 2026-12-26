module

public import awesome_exams.ma212.midterm.y2021_spring.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_7

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-7

原题面：设两个独立随机变量 $X,Y$ 分别服从正态分布 $N(0,1)$ 与 $N(1,1)$，
则 $P\{X+Y\le1\}=\underline{\quad\quad\quad}$。

独立核算与答案：$X+Y\sim N(1,2)$，其均值 $1$ 为对称中心，
故 $P(X+Y\le1)=1/2$。填 $0.5$。
-/

/-- 填空题 2-7：独立 $X\sim N(0,1)$、$Y\sim N(1,1)$ 时
$P(X+Y\le1)=1/2$。 -/
abbrev p2_7_stmt : Prop :=
  IsProbabilityMeasure normalPair27 ∧
    normalPair27.real {p : ℝ × ℝ | p.1 + p.2 ≤ 1} = 1 / 2

end

end awesome_exams.ma212.midterm.y2021_spring.p2_7
