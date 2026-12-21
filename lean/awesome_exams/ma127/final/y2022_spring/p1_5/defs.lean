module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-5 的给定对象

题面考察累次积分
$$\int_0^1\int_y^1 \frac{\cos x}{x}\,dx\,dy.$$
这里的内层积分在 $y>0$ 时为通常积分；在 $y=0$ 处被积函数在 $x=0$ 有奇性，
Lean 的 Bochner 积分对不可积函数取值为 0，而单点 $y=0$ 对关于 $y$ 的外层积分无影响。
交换积分次序后区域为 $0\le y\le x\le1$，被积函数关于二维测度绝对可积，
故该累次积分的值为 $\int_0^1\cos x\,dx=\sin 1$。
-/

/-- 题中的累次积分 $\int_0^1\int_y^1 \frac{\cos x}{x}\,dx\,dy$。 -/
noncomputable def iterated5 : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in y..1, Real.cos x / x

end

end awesome_exams.ma127.final.y2022_spring.p1_5
