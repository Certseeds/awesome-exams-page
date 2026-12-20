module

public import awesome_exams.ma117.final.y2021_fall.p3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p3

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 3 题（计算题）

原题面：求由曲线 $4y=x^2$（$1\le y\le3$）绕 $y$ 轴旋转所产生的旋转曲面面积。

命题 `p3_stmt` 断言旋转曲面面积为
$$\int_1^3 2\pi\cdot\text{radius3}(y)\cdot\text{arcElem3}(y)\,dy
=\frac{16\pi}{3}(4-\sqrt2).$$
其中积分上下限为 $y\in[1,3]$，旋转半径 $r(y)=2\sqrt y$，
弧长元素 $ds=\sqrt{1+(dx/dy)^2}\,dy$（$x=2\sqrt y$，$dx/dy=1/\sqrt y$）。
化简 $2\pi\cdot2\sqrt y\cdot\sqrt{1+1/y}=4\pi\sqrt{y+1}$，
积分得 $\frac{16\pi}{3}(4-\sqrt2)$。
-/

/-- 第 3 题：曲线 $x=\text{curve3}(y)$ 满足 $4y=x^2$（$y\ge0$），且旋转曲面面积为
$\int_1^3 2\pi\,r(y)\,ds(y)=\frac{16\pi}{3}(4-\sqrt2)$。 -/
abbrev p3_stmt : Prop :=
  (∀ y ≥ (0 : ℝ), 4 * y = (curve3 y) ^ 2 ∧ 0 ≤ curve3 y) ∧
  (∫ y in (1 : ℝ)..3,
      2 * Real.pi * radius3 y * arcElem3 y) =
    (16 * Real.pi / 3) * (4 - Real.sqrt 2)

end

end awesome_exams.ma117.final.y2021_fall.p3
