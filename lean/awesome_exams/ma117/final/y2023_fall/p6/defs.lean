module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p6

@[expose] public section

/-!
# MA117 2023 秋 期末 第六题 的给定对象

两个极限的被求极限表达式：
- 6-1：$\dfrac{e^x-1-x}{x^2}$，当 $x\to0$ 时极限为 $\dfrac12$；
- 6-2：$x-x^2\ln\left(1+\dfrac1x\right)$，
  当 $x\to+\infty$ 时极限为 $\dfrac12$。
-/

/-- 第 6-1 题的被求极限表达式 $(e^x-1-x)/x^2$。 -/
noncomputable def expr6_1 (x : ℝ) : ℝ :=
  (Real.exp x - 1 - x) / x ^ 2

/-- 第 6-2 题的被求极限表达式 $x-x^2\ln(1+1/x)$。 -/
noncomputable def expr6_2 (x : ℝ) : ℝ :=
  x - x ^ 2 * Real.log (1 + 1 / x)

end

end awesome_exams.ma117.final.y2023_fall.p6
