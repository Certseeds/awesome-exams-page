module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2023_fall.p6

@[expose] public section

/-!
# MA101a 2023 秋 期中 第 6 题的给定函数

题面：当 $|x|\ge1$ 时 $f(x)=0$；当 $|x|<1$ 时
$f(x)=e^{-\frac{1}{1-x^2}}\sin\frac{1}{1-x^2}$。
-/

/-- 分段函数：$|x|<1$ 时 $e^{-1/(1-x^2)}\sin(1/(1-x^2))$，否则 $0$。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if |x| < 1 then
    Real.exp (-(1 / (1 - x ^ 2))) * Real.sin (1 / (1 - x ^ 2))
  else 0

end

end awesome_exams.ma101a.midterm.y2023_fall.p6
