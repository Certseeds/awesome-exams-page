module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p12

@[expose] public section

/-!
# MA117 2018 秋 期末 第十二题（旋转体体积）的给定对象

题面区域由
$$y=\frac{1}{\sqrt{1+x^2}},\quad y=0,\quad x=-\frac{\sqrt3}{3},\quad x=\sqrt3$$
围成，绕 $x$ 轴旋转。记曲线、左右端点为 `y`、`a`、`b`。
-/

/-- 第十二题中的曲线 $y(x)=\dfrac{1}{\sqrt{1+x^2}}$。 -/
noncomputable def y (x : ℝ) : ℝ :=
  1 / Real.sqrt (1 + x ^ 2)

/-- 左端点 $a=-\dfrac{\sqrt3}{3}$。 -/
noncomputable def a : ℝ :=
  -(Real.sqrt 3 / 3)

/-- 右端点 $b=\sqrt3$。 -/
noncomputable def b : ℝ :=
  Real.sqrt 3

end

end awesome_exams.ma117.final.y2018_fall.p12
