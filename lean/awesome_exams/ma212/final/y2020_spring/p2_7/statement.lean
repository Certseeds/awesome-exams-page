module

public import awesome_exams.ma212.final.y2020_spring.p2_7.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_7

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-7

原题面：随机变量 $X$ 的密度函数
$p(x)=\begin{cases}\frac12,&0<x<2,\\0,&\text{其他},\end{cases}$
则 $X^3$ 的数学期望为 $\underline{\quad\quad\quad}$。

独立核算：
$$
E(X^3)=\int_0^2 x^3\cdot\frac12\,dx
=\frac12\cdot\frac{2^4}{4}
=\frac12\cdot4=2.
$$

答案：$2$。
-/

/-- 第 2-7 题：题设分布确为概率分布，且 $E(X^3)=2$。 -/
abbrev p2_7_stmt : Prop :=
  IsProbabilityMeasure measure27 ∧ (∫ x : ℝ, x ^ 3 ∂measure27) = 2

end

end awesome_exams.ma212.final.y2020_spring.p2_7
