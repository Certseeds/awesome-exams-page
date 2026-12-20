module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p11

@[expose] public section

/-!
# MA117 2018 秋 期末 第十一题（弧长）的给定对象

题面曲线
$$y=\ln\frac{e^x-1}{e^x+1},\qquad x\in[\ln2,\ln3].$$
其导数为
$$y'=\frac{2e^x}{e^{2x}-1}=\frac1{\sinh x}.$$
-/

/-- 第十一题的曲线 $y(x)=\ln\dfrac{e^x-1}{e^x+1}$。 -/
noncomputable def y (x : ℝ) : ℝ :=
  Real.log ((Real.exp x - 1) / (Real.exp x + 1))

/-- 第十一题曲线的导数 $y'(x)=\dfrac{2e^x}{e^{2x}-1}$。 -/
noncomputable def yDeriv (x : ℝ) : ℝ :=
  2 * Real.exp x / (Real.exp (2 * x) - 1)

end

end awesome_exams.ma117.final.y2018_fall.p11
