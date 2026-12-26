module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import awesome_exams.ma212.midterm.y2020_unknown.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_2

open MeasureTheory Filter
open scoped Topology

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-2

原题面：设 $F(x,y)$ 为二维随机变量 $(X,Y)$ 的分布函数，则下列结论错误的是
(A) $F(+\infty,+\infty)=1$、(B) $F(-\infty,-\infty)=0$、
(C) $F(+\infty,y)=1$、(D) $F(x,-\infty)=0$。

答案：(C)。一般 $F(+\infty,y)=F_Y(y)\le1$ 而不恒等于 $1$。
反例：取退化分布 $(X,Y)=(0,0)$ 与 $y=-1$，则对所有 $x$ 有
$F(x,-1)=0$，故 $\lim_{x\to+\infty}F(x,-1)=0\ne1$。
选项 (A)(B)(D) 对任意二维分布函数恒成立。
-/

/-- 选择题 1-2：存在分布函数使 $F(+\infty,y)\ne1$（选项 (C) 错误）。 -/
abbrev p1_2_stmt : Prop :=
  IsProbabilityMeasure delta00_12 ∧
    ¬ Tendsto (fun x : ℝ => cdf12 delta00_12 x (-1)) atTop (𝓝 (1 : ℝ))

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_2
