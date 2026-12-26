module

public import awesome_exams.ma212.midterm.y2023_fall.p3_5.defs
public import Mathlib.Probability.Independence.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-5

原题面：$f(x,y)=1$（$|x|<y<1$），其它为 $0$。
(1) 求 $f_X,f_Y$；(2) 判断独立性；(3) 求两个条件密度。

独立核算与答案：(1) $f_Y(y)=2y$（$0<y<1$），
$f_X(x)=1-|x|$（$|x|<1$），其余为 $0$；
(2) 不独立，例如 $(0,1/4)$ 处 $f\ne f_Xf_Y$；
(3) $f_{X\mid Y}(x\mid y)=1/(2y)$、
$f_{Y\mid X}(y\mid x)=1/(1-|x|)$（在 $|x|<y<1$ 内）。
-/

/-- 解答题 3-5(1)：边缘密度公式
$f_Y(y)=2y\,\mathbf 1_{(0,1)}$、$f_X(x)=(1-|x|)\mathbf 1_{(-1,1)}$。 -/
abbrev p3_5_1_stmt : Prop :=
  IsProbabilityMeasure joint35 ∧
  (∀ y : ℝ, 0 < y → y < 1 → marginalY35 y = 2 * y) ∧
  (∀ y : ℝ, (y ≤ 0 ∨ 1 ≤ y) → marginalY35 y = 0) ∧
  (∀ x : ℝ, |x| < 1 → marginalX35 x = 1 - |x|) ∧
  (∀ x : ℝ, 1 ≤ |x| → marginalX35 x = 0)

/-- 解答题 3-5(2)：$X,Y$ 不独立（存在密度因子分解失败的点，
且坐标投影不独立）。 -/
abbrev p3_5_2_stmt : Prop :=
  ¬ ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1)
      (fun p : ℝ × ℝ => p.2) joint35 ∧
  ∃ x y : ℝ, |x| < y ∧ y < 1 ∧
    jointDensity35 x y ≠ marginalX35 x * marginalY35 y

/-- 解答题 3-5(3)：条件密度在 $|x|<y<1$ 内分别为
$1/(2y)$ 与 $1/(1-|x|)$。 -/
abbrev p3_5_3_stmt : Prop :=
  ∀ x y : ℝ, |x| < y → y < 1 →
    condDensityXY35 x y = 1 / (2 * y) ∧
    condDensityYX35 y x = 1 / (1 - |x|)

/-- 解答题 3-5 三个小问的合取。 -/
abbrev p3_5_stmt : Prop := p3_5_1_stmt ∧ p3_5_2_stmt ∧ p3_5_3_stmt

end

end awesome_exams.ma212.midterm.y2023_fall.p3_5
