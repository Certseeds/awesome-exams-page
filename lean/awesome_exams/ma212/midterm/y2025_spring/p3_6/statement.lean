module

public import awesome_exams.ma212.midterm.y2025_spring.p3_6.defs
public import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-6

原题面：$(X,Y)$ 的联合分布函数为
$F(x,y)=c(1-e^{-2x})(1-e^{-3y})$（$x>0,y>0$），其他为 $0$。
(1) 求 $c$ 与联合密度 $f$；
(2) 求边缘密度 $f_X,f_Y$，判断独立性并说明理由；
(3) 计算 $P(1<X<3,1<Y<2)$。

独立核算与答案：
(1) $c=1$，$f(x,y)=6e^{-2x-3y}$（$x,y>0$），其他为 $0$；
(2) $f_X(x)=2e^{-2x}$（$x>0$）、$f_Y(y)=3e^{-3y}$（$y>0$），
其余为 $0$；联合密度可分解，故 $X,Y$ 独立；
(3) $(e^{-2}-e^{-6})(e^{-3}-e^{-6})$。
-/

/-- 解答题 3-6(1)：由题面分布函数确定 $c=1$，联合密度为
$6e^{-2x-3y}\mathbf 1_{x>0,y>0}$，且其诱导测度等于
$\mathrm{Exp}(2)\otimes\mathrm{Exp}(3)$。 -/
abbrev p3_6_1_stmt : Prop :=
  IsProbabilityMeasure pair36 ∧
  (∀ x y : ℝ, cdf36 x y = cdfFormula36 1 x y) ∧
  (∀ c : ℝ, (∀ x y : ℝ, cdf36 x y = cdfFormula36 c x y) → c = 1) ∧
  jointMeasure36 = pair36

/-- 解答题 3-6(2)：边缘密度公式、联合密度分解以及 $X,Y$ 独立。 -/
abbrev p3_6_2_stmt : Prop :=
  (∀ x : ℝ, marginalX36 x =
    if 0 < x then 2 * Real.exp (-(2 * x)) else 0) ∧
  (∀ y : ℝ, marginalY36 y =
    if 0 < y then 3 * Real.exp (-(3 * y)) else 0) ∧
  (∀ x y : ℝ, jointPDF36 x y = marginalX36 x * marginalY36 y) ∧
  ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1)
    (fun p : ℝ × ℝ => p.2) pair36

/-- 解答题 3-6(3)：$P(1<X<3,1<Y<2)=(e^{-2}-e^{-6})(e^{-3}-e^{-6})$。 -/
abbrev p3_6_3_stmt : Prop :=
  pair36.real {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < 3 ∧ 1 < p.2 ∧ p.2 < 2} =
    (Real.exp (-2) - Real.exp (-6)) * (Real.exp (-3) - Real.exp (-6))

/-- 解答题 3-6 三个小问的合取。 -/
abbrev p3_6_stmt : Prop :=
  p3_6_1_stmt ∧ p3_6_2_stmt ∧ p3_6_3_stmt

end

end awesome_exams.ma212.midterm.y2025_spring.p3_6
