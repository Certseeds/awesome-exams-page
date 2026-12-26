module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_2

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-2 的给定对象

题面中的函数
$$f(x)=\ln x-\frac{x}{e}+C,\qquad C>0.$$
-/

/-- 第 1-2 题的函数 $f(x)=\ln x-\dfrac{x}{e}+C$（自然定义域 $x>0$）。 -/
noncomputable def f1_2 (C x : ℝ) : ℝ :=
  Real.log x - x / Real.exp 1 + C

end

end awesome_exams.ma117.final.y2023_fall.p1_2
