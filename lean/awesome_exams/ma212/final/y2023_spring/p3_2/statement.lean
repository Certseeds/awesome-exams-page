module

public import awesome_exams.ma212.final.y2023_spring.p3_2.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_2

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-2

原题面：设随机变量 $(X,Y)$ 的联合频率函数为

| $X\backslash Y$ | 1 | 2 | 3 |
|---|---|---|---|
| 0 | 0.1 | 0.1 | 0.2 |
| 1 | 0.1 | 0.2 | 0.3 |

求：
(1) $(X,Y)$ 的边际频率函数并判断 $X$ 与 $Y$ 是否相互独立；
(2) $Z=\max(X,Y)$ 的频率函数；
(3) $Z$ 的方差 $D(Z)$。

独立计算：
(1) 对 $X$ 求和：$P(X=0)=0.1+0.1+0.2=0.4$，$P(X=1)=0.6$。
对 $Y$ 求和：$P(Y=1)=0.2$，$P(Y=2)=0.3$，$P(Y=3)=0.5$。
但 $P(X=0,Y=1)=0.1\ne P(X=0)P(Y=1)=0.4\times0.2=0.08$，
故 $X$ 与 $Y$ 不独立。
(2) 因所有可能取值满足 $Y\ge1$ 且 $X\le1$，恒有
$Z=\max(X,Y)=Y$（当 $Y=1$ 时 $X\le1$ 亦得 $\max=1$）。故 $Z$ 的
频率函数与 $Y$ 相同：$P(Z=1)=0.2,\ P(Z=2)=0.3,\ P(Z=3)=0.5$。
(3) $E(Z)=0.2+0.6+1.5=2.3$，
$E(Z^2)=0.2+1.2+4.5=5.9$，故
$D(Z)=5.9-2.3^2=5.9-5.29=0.61$。
答案：(1) 如上述边际分布，且不独立；(2) $(0.2,0.3,0.5)$；
(3) $0.61$。
-/

/-- 3-2(1)：边际频率函数及不独立的结论。 -/
abbrev p3_2_1_stmt : Prop :=
  IsProbabilityMeasure jointMeasure32 ∧
    margX32 0 = 2 / 5 ∧ margX32 1 = 3 / 5 ∧
    margY32 0 = 1 / 5 ∧ margY32 1 = 3 / 10 ∧ margY32 2 = 1 / 2 ∧
    ¬ IsIndependent32

/-- 3-2(2)：$Z=\max(X,Y)$ 的频率函数。 -/
abbrev p3_2_2_stmt : Prop :=
  margZ32 0 = 1 / 5 ∧ margZ32 1 = 3 / 10 ∧ margZ32 2 = 1 / 2

/-- 3-2(3)：$Z$ 的方差 $D(Z)=61/100$。 -/
abbrev p3_2_3_stmt : Prop :=
  variance zVal32 jointMeasure32 = 61 / 100

/-- 第 3-2 题：三个小问的结论同时成立。 -/
abbrev p3_2_stmt : Prop :=
  p3_2_1_stmt ∧ p3_2_2_stmt ∧ p3_2_3_stmt

end

end awesome_exams.ma212.final.y2023_spring.p3_2
