module

public import awesome_exams.ma212.midterm.y2023_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-5

原题面：随机变量 $X,Y$ 相互独立，$X\sim N(0,1)$、$Y\sim N(1,1)$，
则下列结论正确的是（ ）
(A) $P(X-Y\le0)=0.5$；(B) $P(X-Y\le1)=0.5$；
(C) $P(X+Y\le0)=0.5$；(D) $P(X+Y\le1)=0.5$。

独立核算与答案：$X-Y\sim N(-1,2)$、$X+Y\sim N(1,2)$。
$P(X+Y\le1)=\Phi((1-1)/\sqrt2)=\Phi(0)=1/2$；而
$P(X-Y\le0)=\Phi(1/\sqrt2)\ne1/2$、
$P(X-Y\le1)=\Phi(\sqrt2)\ne1/2$、
$P(X+Y\le0)=\Phi(-1/\sqrt2)\ne1/2$。
故正确选项为 (D)。
-/

/-- 选择题 1-5（选项 (D)）：独立 $X\sim N(0,1)$、$Y\sim N(1,1)$ 时
$P(X+Y\le1)=1/2$，且其余三个选项中的概率均不等于 $1/2$。 -/
abbrev p1_5_stmt : Prop :=
  IsProbabilityMeasure jointMeasure15 ∧
    jointMeasure15.real {p : ℝ × ℝ | p.1 + p.2 ≤ 1} = 1 / 2 ∧
    jointMeasure15.real {p : ℝ × ℝ | p.1 - p.2 ≤ 0} ≠ 1 / 2 ∧
    jointMeasure15.real {p : ℝ × ℝ | p.1 - p.2 ≤ 1} ≠ 1 / 2 ∧
    jointMeasure15.real {p : ℝ × ℝ | p.1 + p.2 ≤ 0} ≠ 1 / 2

end

end awesome_exams.ma212.midterm.y2023_fall.p1_5
