module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-5

原题面：设 $X\sim N(0,1)$、$Y\sim N(1,1)$ 且 $X,Y$ 相互独立，
则下列选项正确的是
(A) $P(X+Y\le0)=\frac12$、(B) $P(X+Y\le1)=\frac12$、
(C) $P(X-Y\le0)=\frac12$、(D) $P(X-Y\le1)=\frac12$。

答案：(B)。独立正态变量之和仍为正态，$X+Y\sim N(0+1,1+1)=N(1,2)$，
关于均值 $1$ 对称，故 $P(X+Y\le1)=\frac12$。
其余选项：$X+Y\sim N(1,2)$ 时 $P(X+Y\le0)=\Phi(-1/\sqrt2)\ne\frac12$；
$X-Y\sim N(-1,2)$ 时
$P(X-Y\le0)=\Phi(1/\sqrt2)\ne\frac12$、
$P(X-Y\le1)=\Phi(\sqrt2)\ne\frac12$。
-/

/-- 选择题 1-5：$X\sim N(0,1)$、$Y\sim N(1,1)$ 独立时
$P(X+Y\le1)=1/2$。 -/
abbrev p1_5_stmt : Prop :=
  IsProbabilityMeasure normalPair15 ∧
    normalPair15.real {p : ℝ × ℝ | p.1 + p.2 ≤ 1} = 1 / 2

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_5
