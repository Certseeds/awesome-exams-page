module

public import Mathlib.Probability.HasLaw
public import awesome_exams.ma212.final.y2022_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-3

题面：设随机变量 $X$ 的密度函数为
$$f(x)=\begin{cases}e^{-x},&x>0\\0,&x\le 0\end{cases},$$
则条件概率 $p\{X\le 2\mid X\ge 1\}=$ $\underline{\quad\quad\quad}$。

独立核算：
$$
P(X\ge 1)=\int_1^\infty e^{-x}\,dx=e^{-1},
\qquad
P(1\le X\le 2)=\int_1^2 e^{-x}\,dx=e^{-1}-e^{-2},
$$
故
$$
P(X\le 2\mid X\ge 1)
=\frac{P(1\le X\le 2)}{P(X\ge 1)}
=\frac{e^{-1}-e^{-2}}{e^{-1}}
=1-e^{-1}.
$$
（这正是指数分布的无记忆性。）

答案：$1-e^{-1}$。
-/

/-- 第 2-3 题：对于上述指数分布随机变量 $X$，
条件概率 $P(X\le 2\mid X\ge 1)=1-e^{-1}$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ),
    HasLaw X law23 P →
    condProb P {ω | X ω ≤ 2} {ω | 1 ≤ X ω} = 1 - Real.exp (-1)

end

end awesome_exams.ma212.final.y2022_spring.p2_3
