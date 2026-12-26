module

public import awesome_exams.ma212.midterm.y2021_spring.p2_9.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-9

原题面：设两个独立随机变量 $X,Y$ 均服从均匀分布 $U[0,3]$，
则 $P\{\max\{X,Y\}\le1\}=\underline{\quad\quad\quad}$。

独立核算与答案：$P(X\le1)=P(Y\le1)=\frac13$，由独立性
$$P(\max\{X,Y\}\le1)=P(X\le1,\ Y\le1)=\left(\frac13\right)^2=\frac19.$$
故填 $\frac19$。
-/

/-- 填空题 2-9：独立 $X,Y\sim U[0,3]$ 时
$P(\max\{X,Y\}\le1)=1/9$。 -/
abbrev p2_9_stmt : Prop :=
  IsProbabilityMeasure joint29 ∧
    joint29.real {p : ℝ × ℝ | max p.1 p.2 ≤ 1} = 1 / 9

end

end awesome_exams.ma212.midterm.y2021_spring.p2_9
