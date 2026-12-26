module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_7

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-7

原题面：随机变量 $X$ 的概率密度函数为
$f(x)=\begin{cases}e^{-x},&x>0\\0,&x\le0\end{cases}$，
则 $P(X\le2\mid X\ge1)=\underline{\quad\quad\quad}$。

答案：$1-e^{-1}$。该分布为 $\mathrm{EXP}(1)$，
由条件概率定义
$$P(X\le2\mid X\ge1)=\frac{P(1\le X\le2)}{P(X\ge1)}
=\frac{e^{-1}-e^{-2}}{e^{-1}}=1-e^{-1}.$$
-/

/-- 填空题 2-7：$\mathrm{EXP}(1)$ 下 $P(X\le2\mid X\ge1)=1-e^{-1}$。 -/
abbrev p2_7_stmt : Prop :=
  IsProbabilityMeasure exp1Measure27 ∧
    condProb27 (Set.Iic (2 : ℝ)) (Set.Ici (1 : ℝ)) = 1 - Real.exp (-1)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_7
