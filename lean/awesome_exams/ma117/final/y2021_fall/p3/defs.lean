module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p3

@[expose] public section

/-!
# MA117 2021 秋 期末 第 3 题（计算题）的给定对象

原题面：求由曲线 $4y=x^2$（$1\le y\le3$）绕 $y$ 轴旋转所产生的旋转曲面面积。

答案：$\dfrac{16\pi}{3}(4-\sqrt2)$。

几何与积分推导：
- 由 $4y=x^2$ 得 $x=\pm2\sqrt y$；绕 $y$ 轴旋转时左右两支生成同一曲面，
  取右支 $x=2\sqrt y$（$1\le y\le3$），旋转半径 $r(y)=x=2\sqrt y$；
- $\dfrac{dx}{dy}=\dfrac1{\sqrt y}$，弧长元素
  $ds=\sqrt{1+\left(\dfrac{dx}{dy}\right)^2}\,dy
  =\sqrt{1+\dfrac1y}\,dy$；
- 旋转曲面面积公式
  $$S=\int_{1}^{3}2\pi\,r(y)\,ds
  =\int_1^3 2\pi\cdot2\sqrt y\cdot\sqrt{1+\frac1y}\,dy
  =4\pi\int_1^3\sqrt{y+1}\,dy.$$
- $\int_1^3\sqrt{y+1}\,dy
  =\frac23\left[(y+1)^{3/2}\right]_1^3
  =\frac23(8-2\sqrt2)$，故
  $$S=4\pi\cdot\frac23(8-2\sqrt2)
  =\frac{8\pi}{3}(8-2\sqrt2)
  =\frac{16\pi}{3}(4-\sqrt2).$$
-/

/-- 曲线 $4y=x^2$ 在 $1\le y\le3$ 上的右支参数化 $x=2\sqrt y$。 -/
noncomputable def curve3 (y : ℝ) : ℝ := 2 * Real.sqrt y

/-- 绕 $y$ 轴旋转的旋转半径 $r(y)=|x|=2\sqrt y$。 -/
noncomputable def radius3 (y : ℝ) : ℝ := 2 * Real.sqrt y

/-- 弧长元素 $\sqrt{1+(x'(y))^2}$。 -/
noncomputable def arcElem3 (y : ℝ) : ℝ :=
  Real.sqrt (1 + (deriv curve3 y) ^ 2)

end

end awesome_exams.ma117.final.y2021_fall.p3
