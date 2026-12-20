module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-5 题（填空题）的给定对象

原题面：若 $\displaystyle\int_0^1\frac{e^x}{x+1}\,dx=a$，则
$\displaystyle\int_0^1\frac{e^x}{(x+1)^2}\,dx=\underline{\quad\quad\quad}$。

计算：注意到
$$\frac{d}{dx}\left(-\frac{e^x}{x+1}\right)
  =-\frac{e^x}{x+1}+\frac{e^x}{(x+1)^2},$$
故
$$\frac{e^x}{(x+1)^2}
  =\frac{d}{dx}\left(-\frac{e^x}{x+1}\right)+\frac{e^x}{x+1}.$$
在 $[0,1]$ 上积分得
$$\int_0^1\frac{e^x}{(x+1)^2}\,dx
  =\left[-\frac{e^x}{x+1}\right]_0^1+a
  =-\frac e2+1+a=a+1-\frac e2.$$
（$\int_0^1\frac{e^x}{x+1}dx$ 本身非初等，但仍以 $a$ 表示其值。）

答案：$a+1-\dfrac e2$。
-/

/-- 第 2-5 题中的积分 $I_a=\int_0^1\dfrac{e^x}{x+1}\,dx$。 -/
noncomputable def I2_5a : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp x / (x + 1)

/-- 第 2-5 题中的积分 $I_b=\int_0^1\dfrac{e^x}{(x+1)^2}\,dx$。 -/
noncomputable def I2_5b : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp x / (x + 1) ^ 2

end

end awesome_exams.ma117.final.y2022_fall.p2_5
