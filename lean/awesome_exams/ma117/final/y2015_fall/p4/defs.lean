module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p4

@[expose] public section

/-- 第 4 题含参数 $a,b$ 的分段函数：
$x<0$ 时为 $\dfrac{\sin(ax)}{\sqrt{1-\cos x}}$，$x=0$ 时为 $b$，
$x>0$ 时为 $\dfrac1x\bigl(\ln x-\ln(x^2+x)\bigr)$。 -/
noncomputable def f4 (a b : ℝ) : ℝ → ℝ :=
  fun x =>
    if x < 0 then
      Real.sin (a * x) / Real.sqrt (1 - Real.cos x)
    else if x = 0 then
      b
    else
      (1 / x) * (Real.log x - Real.log (x ^ 2 + x))

end

end awesome_exams.ma117.final.y2015_fall.p4
