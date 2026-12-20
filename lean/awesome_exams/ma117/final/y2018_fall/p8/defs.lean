module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p8

@[expose] public section

/-!
# MA117 2018 秋 期末 第八题（求导数）的给定对象

题面两个函数：
- 8(1)：$f_1(x)=\left(\dfrac{\sin x}{x}\right)^{x^2}$，$0<x<\dfrac{\pi}{2}$；
- 8(2)：$f_2(x)=\left(\dfrac{(x+2)(x-1)}{(x-2)(x+3)}\right)^{5}$，$x>2$。
-/

/-- 8(1) 中的函数 $f_1(x)=\left(\dfrac{\sin x}{x}\right)^{x^2}$。 -/
noncomputable def f1 (x : ℝ) : ℝ :=
  Real.rpow (Real.sin x / x) (x ^ 2)

/-- 8(2) 中的内层有理函数 $g_2(x)=\dfrac{(x+2)(x-1)}{(x-2)(x+3)}$。 -/
noncomputable def g2 (x : ℝ) : ℝ :=
  ((x + 2) * (x - 1)) / ((x - 2) * (x + 3))

/-- 8(2) 中的函数 $f_2(x)=g_2(x)^5$。 -/
noncomputable def f2 (x : ℝ) : ℝ :=
  g2 x ^ 5

end

end awesome_exams.ma117.final.y2018_fall.p8
