module

public import awesome_exams.ma212.midterm.y2022_fall.p3_6.defs
public import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-6

原题面：$(X,Y)$ 的联合密度为
$f(x,y)=Ae^{-(x+2y)}$（$0<y<x$），其它为 $0$。
(1) 求 $A$；(2) 求 $f_{Y\mid X}(y\mid x)$；
(3) 求 $F_{X\mid Y}(x\mid y)$；(4) 判断 $X,Y$ 是否独立。

独立核算与答案：
(1) $A=3$；
(2) $f_{Y\mid X}(y\mid x)=\dfrac{2e^{-2y}}{1-e^{-2x}}$
（$0<y<x$），其它 $y$ 为 $0$；
(3) 对 $y>0$，
$F_{X\mid Y}(x\mid y)=1-e^{-(x-y)}$（$x>y$），
$x\le y$ 时为 $0$；
(4) 不独立（联合密度不能分解为边缘密度之积）。
-/

/-- 解答题 3-6(1)：归一化当且仅当 $A=3$。 -/
abbrev p3_6_1_stmt : Prop :=
  IsProbabilityMeasure (jointMeasure36 3) ∧
  (∀ A : ℝ, IsProbabilityMeasure (jointMeasure36 A) ↔ A = 3)

/-- 解答题 3-6(2)：$X$ 的边缘密度与条件密度 $f_{Y\mid X}$。 -/
abbrev p3_6_2_stmt : Prop :=
  (∀ x : ℝ, 0 < x →
    marginalX36 x =
      (3 : ℝ) / 2 * Real.exp (-x) * (1 - Real.exp (-2 * x))) ∧
  (∀ x y : ℝ, 0 < x →
    condDensityYX36 y x =
      if 0 < y ∧ y < x then
        2 * Real.exp (-2 * y) / (1 - Real.exp (-2 * x))
      else 0)

/-- 解答题 3-6(3)：$Y$ 的边缘密度与条件分布函数 $F_{X\mid Y}$。 -/
abbrev p3_6_3_stmt : Prop :=
  (∀ y : ℝ, 0 < y → marginalY36 y = 3 * Real.exp (-3 * y)) ∧
  (∀ x y : ℝ, 0 < y →
    condCDFXY36 x y =
      if y < x then 1 - Real.exp (-(x - y)) else 0)

/-- 解答题 3-6(4)：$X,Y$ 不独立，且联合密度与边缘密度之积
不恒等（给出反例点）。 -/
abbrev p3_6_4_stmt : Prop :=
  ¬ ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1)
      (fun p : ℝ × ℝ => p.2) (jointMeasure36 3) ∧
    ∃ x y : ℝ, jointPDF36 3 x y ≠ marginalX36 x * marginalY36 y

/-- 解答题 3-6 四个小问的合取。 -/
abbrev p3_6_stmt : Prop :=
  p3_6_1_stmt ∧ p3_6_2_stmt ∧ p3_6_3_stmt ∧ p3_6_4_stmt

end

end awesome_exams.ma212.midterm.y2022_fall.p3_6
