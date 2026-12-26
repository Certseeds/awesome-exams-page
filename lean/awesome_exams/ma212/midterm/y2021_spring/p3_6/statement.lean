module

public import awesome_exams.ma212.midterm.y2021_spring.p3_6.defs
public import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-6

原题面：设二维随机变量 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}k e^{-(x+y)},&0<x<1,\ 0<y<\infty,\\0,&\text{其它}.\end{cases}$$
(a) 求常数 $k$；(b) 求边缘密度 $f_X(x),f_Y(y)$；
(c) 求 $Z=\max\{X,Y\}$ 的分布函数。

独立核算与答案：
(a) 由归一化 $1=k(1-e^{-1})$ 得 $k=1/(1-e^{-1})$。
(b) $f_X(x)=\dfrac{e^{-x}}{1-e^{-1}}$（$0<x<1$），其它为 $0$；
$f_Y(y)=e^{-y}$（$y>0$），其它为 $0$。
(c) 因 $f(x,y)=f_X(x)f_Y(y)$，$X,Y$ 独立，故
$$F_Z(u)=\begin{cases}
0,&u<0,\\
\dfrac{(1-e^{-u})^2}{1-e^{-1}},&0\le u<1,\\
1-e^{-u},&u\ge1.
\end{cases}$$
端点 $x=1$、$y=0$、$u=1$ 处的取法对概率与分布函数无影响，分段等式按题面答案采用。
-/

/-- 解答题 3-6：联合密度归一化常数、
两个边缘密度、独立性以及 $Z=\max\{X,Y\}$ 的分布函数。 -/
abbrev p3_6_stmt : Prop :=
  IsProbabilityMeasure (jointMeasure36 kValue36) ∧
  (∀ k : ℝ, IsProbabilityMeasure (jointMeasure36 k) → k = kValue36) ∧
  (∀ x : ℝ, marginalX36 x = fX36 x) ∧
  (∀ y : ℝ, marginalY36 y = fY36 y) ∧
  ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2)
    (jointMeasure36 kValue36) ∧
  (∀ u : ℝ, maxLaw36.real (Set.Iic u) = cdfZ36 u)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_6
