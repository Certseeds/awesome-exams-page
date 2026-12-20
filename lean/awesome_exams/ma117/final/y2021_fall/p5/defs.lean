module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p5

@[expose] public section

/-!
# MA117 2021 秋 期末 第 5 题（计算题）的给定对象

原题面：若直线 $y=x$ 与曲线 $y=\log_a x$ 相切，求 $a$ 的值。

答案：$a=e^{1/e}$。

推理：设切点为 $(x,x)$（$x>0$）。曲线 $y=\log_a x=\dfrac{\ln x}{\ln a}$
在该点处函数值为 $x$、切线斜率为 $1$，故
$$\frac{\ln x}{\ln a}=x,\qquad
\frac{1}{x\ln a}=1.$$
第二式给出 $\ln a=\dfrac1x$；代入第一式得 $\ln x=1$，故 $x=e$，
从而 $\ln a=\dfrac1e$，$a=e^{1/e}$。
-/

/-- 第 5 题的曲线 $y=\log_a x$（用 Mathlib 的 `Real.logb a x` 表示）。 -/
noncomputable def curve5 (a : ℝ) : ℝ → ℝ :=
  fun x : ℝ => Real.logb a x

end

end awesome_exams.ma117.final.y2021_fall.p5
