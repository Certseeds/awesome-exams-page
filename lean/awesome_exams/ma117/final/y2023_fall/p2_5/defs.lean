module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_5

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-5 的给定对象

题面变上限积分函数
$$f(x)=\int_{\pi/2}^{x}e^{\sin t}\,dt.$$
有 $f(\pi/2)=0$，且 $f'(x)=e^{\sin x}>0$，故 $f$ 严格递增；
被积函数 $e^{\sin t}$ 为正周期函数，其积分在 $x\to\pm\infty$ 时分别趋于
$\pm\infty$，所以 $f:\mathbb R\to\mathbb R$ 是双射，存在全局反函数。
-/

/-- 第 2-5 题的函数 $f(x)=\int_{\pi/2}^{x}e^{\sin t}\,dt$。 -/
noncomputable def f2_5 (x : ℝ) : ℝ :=
  ∫ t in (Real.pi / 2)..x, Real.exp (Real.sin t)

end

end awesome_exams.ma117.final.y2023_fall.p2_5
