module

public import Mathlib.Probability.HasLaw
public import awesome_exams.ma212.final.y2022_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-4

题面：设随机变量 $X$ 的密度函数为
$$f(x)=\begin{cases}2x,&0<x<1,\\0,&\text{其它},\end{cases}$$
则 $P\{X\ge -1\}=$ $\underline{\quad\quad\quad}$。

独立核算：该密度在 $(0,1)$ 外恒为零，故 $X$ 几乎处处取值于 $(0,1)$；
而 $(0,1)\subset[-1,\infty)$。因此
$$
P\{X\ge -1\}=\int_{-1}^{\infty}f(x)\,dx
=\int_{-1}^{0}0\,dx+\int_{0}^{1}2x\,dx+\int_{1}^{\infty}0\,dx
=1.
$$

答案：$1$。
-/

/-- 第 2-4 题：对于上述密度对应的随机变量 $X$，$P\{X\ge -1\}=1$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ),
    HasLaw X law24 P →
    prob P {ω | -1 ≤ X ω} = 1

end

end awesome_exams.ma212.final.y2022_spring.p2_4
