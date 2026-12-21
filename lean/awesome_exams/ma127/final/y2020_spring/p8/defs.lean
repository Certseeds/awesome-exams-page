module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p8

@[expose] public section

/-!
# MA127 2020 春 期末 第 8 题的给定对象

原题面：求 $f(x,y)=e^{-x^2-y^2}(x^2+2y^2)$ 在闭圆盘
$x^2+y^2\le4$ 上的绝对最大值与最小值。

形式化口径：$f$ 视为 $\mathbb R^2\to\mathbb R$（`f8`），闭圆盘用
`disk8 = {(x,y) | x^2+y^2≤4}` 表示。
-/

/-- 题设函数 $f(x,y)=e^{-x^2-y^2}(x^2+2y^2)$，定义在 $\mathbb R^2$ 上。 -/
noncomputable def f8 (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + 2 * p.2 ^ 2)

/-- 闭圆盘 $x^2+y^2\le4$。 -/
def disk8 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4}

/-- 候选极大值点 $(0,1)$。 -/
def maxPointA8 : ℝ × ℝ := (0, 1)

/-- 候选极大值点 $(0,-1)$。 -/
def maxPointB8 : ℝ × ℝ := (0, -1)

/-- 候选极小值点 $(0,0)$。 -/
def minPoint8 : ℝ × ℝ := (0, 0)

end

end awesome_exams.ma127.final.y2020_spring.p8
