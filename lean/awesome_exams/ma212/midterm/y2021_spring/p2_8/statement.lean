module

public import awesome_exams.ma212.midterm.y2021_spring.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-8

原题面：设 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}\frac12,&x\in[0,1],\ y\in[0,2],\\0,&\text{其它}.\end{cases}$$
则事件 $\{X\le0.5\}$ 与 $\{Y\le0.5\}$ 至少一个发生的概率为
$\underline{\quad\quad\quad}$。

独立核算与答案：对立事件 $\{X>1/2,\ Y>1/2\}$ 位于矩形内，面积为
$\frac12\cdot\frac32=\frac34$，其概率为 $\frac12\cdot\frac34=\frac38$。
因此至少一个发生的概率为 $1-\frac38=\frac58$。
-/

/-- 填空题 2-8：$P(X\le1/2\ \text{或}\ Y\le1/2)=5/8$。 -/
abbrev p2_8_stmt : Prop :=
  IsProbabilityMeasure joint28 ∧
    joint28.real {p : ℝ × ℝ | p.1 ≤ 1 / 2 ∨ p.2 ≤ 1 / 2} = 5 / 8

end

end awesome_exams.ma212.midterm.y2021_spring.p2_8
