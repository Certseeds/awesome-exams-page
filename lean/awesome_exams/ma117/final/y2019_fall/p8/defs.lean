module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p8

@[expose] public section

/-!
# MA117 2019 秋 期末 第 8 题

题面：设 $f(x)=e^{g(x)}$，其中
$g(x)=\int_2^{x^2/2}\frac{t}{1+t^4}\,dt$，求 $f'(2)$。

计算：由微积分基本定理与链式法则，
$g'(x)=\frac{x^2/2}{1+(x^2/2)^4}\cdot x$，
$g(2)=\int_2^2=0$，$g'(2)=\frac{2}{17}\cdot 2=\frac4{17}$，
故 $f'(2)=e^{g(2)}g'(2)=\frac4{17}$。

形式化约定：变限积分用 `intervalIntegral`；结论用 `deriv f8 2 = 4/17`。
-/

/-- 题面中的变限积分函数 $g(x)=\int_2^{x^2/2}\frac{t}{1+t^4}\,dt$。 -/
noncomputable def g8 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..(x ^ 2 / 2), t / (1 + t ^ 4)

/-- 题面中的函数 $f(x)=e^{g(x)}$。 -/
noncomputable def f8 (x : ℝ) : ℝ :=
  Real.exp (g8 x)

end

end awesome_exams.ma117.final.y2019_fall.p8
