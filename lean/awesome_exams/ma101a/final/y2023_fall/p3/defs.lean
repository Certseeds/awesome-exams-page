module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2023_fall.p3

@[expose] public section

/-!
# MA101a 2023 秋 期末 第 3 题（3-1、3-2）的给定对象

- 3-1：曲线方程 $x^3+y^3-3axy=0$（$a>0$ 为常数）定义关系 `rel`。
- 3-2：变限积分函数 $f(x)=\int_x^{x+1}\ln(1+t^2)\,dt$。
-/

/-- 3-1 中的隐函数关系 $x^3+y^3-3axy=0$。 -/
def rel (a x y : ℝ) : Prop := x ^ 3 + y ^ 3 - 3 * a * x * y = 0

/-- 3-2 中的函数 $f(x)=\int_x^{x+1}\ln(1+t^2)\,dt$。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in x..(x + 1), Real.log (1 + t ^ 2)

end

end awesome_exams.ma101a.final.y2023_fall.p3
