module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_4

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2021 春 期中 选择题 1-4 的给定对象

题面函数
$$f(x,y)=\varphi(x+y)+\varphi(x-y)+\int_{x-y}^{x+y}\psi(t)\,dt.$$
这里用区间积分 `∫ t in (x - y)..(x + y), ψ t` 直接表示定积分，
$\varphi,\psi:\mathbb R\to\mathbb R$ 为给定函数。
-/

/-- 第 1-4 题给定的函数
$f(x,y)=\varphi(x+y)+\varphi(x-y)+\int_{x-y}^{x+y}\psi(t)\,dt$。 -/
noncomputable def f14 (φ ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φ (x + y) + φ (x - y) + ∫ t in (x - y)..(x + y), ψ t

end

end awesome_exams.ma127.midterm.y2021_spring.p1_4
