module

public import awesome_exams.ma212.midterm.y2021_spring.p3_5.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-5

原题面：设随机变量 $X,Y$ 的分布函数分别为
$$F_X(x)=\begin{cases}0,&x<0,\\\frac13,&0\le x<1,\\1,&x\ge1,\end{cases}
\quad
F_Y(y)=\begin{cases}0,&y<1,\\\frac12,&1\le y<2,\\1,&y\ge2,\end{cases}$$
且 $P(X=1,Y=1)=\frac13$。
(a) 求 $X,Y$ 的联合频率函数；(b) 判断 $X,Y$ 是否独立；
(c) 求 $P(X=k\mid Y=1)$。

独立核算与答案：联合分布表为
$$P(0,1)=P(0,2)=\frac16,\qquad
P(1,1)=P(1,2)=\frac13.$$
由于 $P(0,1)=\frac16=\frac13\cdot\frac12$、
$P(1,1)=\frac13=\frac23\cdot\frac12$ 等各格均满足可乘性，
故 $X,Y$ 独立；于是 $P(X=k\mid Y=1)=P(X=k)$，
即 $P(X=0\mid Y=1)=\frac13$、$P(X=1\mid Y=1)=\frac23$。
-/

/-- 解答题 3-5：给出的联合测度与边缘分布函数一致、联合表满足
指定值、$X,Y$ 独立，且 $P(X=k\mid Y=1)=P(X=k)$。 -/
abbrev p3_5_stmt : Prop :=
  IsProbabilityMeasure joint35 ∧
  (∀ x : ℝ, joint35.real {p : Fin 2 × Fin 2 | xVal35 p ≤ x} = cdfX35 x) ∧
  (∀ y : ℝ, joint35.real {p : Fin 2 × Fin 2 | yVal35 p ≤ y} = cdfY35 y) ∧
  joint35.real {p : Fin 2 × Fin 2 | p.1 = 1 ∧ p.2 = 0} = 1 / 3 ∧
  joint35.real {p : Fin 2 × Fin 2 | p.1 = 0 ∧ p.2 = 0} = 1 / 6 ∧
  joint35.real {p : Fin 2 × Fin 2 | p.1 = 0 ∧ p.2 = 1} = 1 / 6 ∧
  joint35.real {p : Fin 2 × Fin 2 | p.1 = 1 ∧ p.2 = 1} = 1 / 3 ∧
  (∀ i j : Fin 2,
    joint35.real {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = j} =
      joint35.real {p : Fin 2 × Fin 2 | p.1 = i} *
        joint35.real {p : Fin 2 × Fin 2 | p.2 = j}) ∧
  (∀ i : Fin 2,
    condProb35 {p : Fin 2 × Fin 2 | p.1 = i ∧ p.2 = 0}
        {p : Fin 2 × Fin 2 | p.2 = 0} =
      joint35.real {p : Fin 2 × Fin 2 | p.1 = i}) ∧
  condProb35 {p : Fin 2 × Fin 2 | p.1 = 0 ∧ p.2 = 0}
      {p : Fin 2 × Fin 2 | p.2 = 0} = 1 / 3 ∧
  condProb35 {p : Fin 2 × Fin 2 | p.1 = 1 ∧ p.2 = 0}
      {p : Fin 2 × Fin 2 | p.2 = 0} = 2 / 3

end

end awesome_exams.ma212.midterm.y2021_spring.p3_5
