module

public import awesome_exams.ma212.midterm.y2025_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-4

原题面：随机变量 $X$ 的密度为 $f_X(x)=1-|x|$（$-1\le x\le1$），其他为 $0$。
求其分布函数在 $x=\frac12$ 处的值。选项：
(A) $\frac18$、(B) $\frac38$、(C) $\frac58$、(D) $\frac78$。

独立核算与答案：
$$F\!\left(\frac12\right)=\int_{-1}^{1/2}(1-|x|)\,dx
=\frac12+\int_0^{1/2}(1-x)\,dx
=\frac12+\frac38=\frac78,$$
正确选项为 (D)。
-/

/-- 选择题 1-4：该密度归一化为概率测度，且
$F(1/2)=P(X\le 1/2)=7/8$。 -/
abbrev p1_4_stmt : Prop :=
  IsProbabilityMeasure measure14 ∧
    measure14.real (Set.Iic ((1 : ℝ) / 2)) = 7 / 8

end

end awesome_exams.ma212.midterm.y2025_spring.p1_4
