module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p3

@[expose] public section

/-!
# MA117 2020 秋 期末 第 3 题（计算题）的给定对象

原题面：区域 $D$ 由曲线 $y=\ln\sqrt{x-1}$、直线 $x=5$ 与 $x$ 轴围成。
- 3-1：求区域 $D$ 的面积；
- 3-2：求区域 $D$ 绕直线 $x=5$ 旋转所得旋转体的体积。

区域分析：曲线与 $x$ 轴交于 $x=2$（$\ln\sqrt{x-1}=0\iff x-1=1$），
在 $x=5$ 处纵坐标为 $\ln\sqrt4=\ln2$；因此在 $x\in[2,5]$ 上
$0\le y\le\ln\sqrt{x-1}$，即
$$D=\{(x,y):2\le x\le5,\ 0\le y\le\ln\sqrt{x-1}\}.$$

答案：
- 3-1：面积 $\int_2^5\ln\sqrt{x-1}\,dx=4\ln2-\frac32$；
- 3-2：绕 $x=5$ 旋转，用水平薄片（垫圈/圆盘）法，高度 $y$ 处截面半径
  $5-(1+e^{2y})=4-e^{2y}$，$y\in[0,\ln2]$，体积
  $\pi\int_0^{\ln2}(4-e^{2y})^2\,dy=\pi\bigl(16\ln2-\frac{33}4\bigr)$。
-/

/-- 第 3 题的边界曲线 $y=\ln\sqrt{x-1}$。 -/
noncomputable def curve3 (x : ℝ) : ℝ :=
  Real.log (Real.sqrt (x - 1))

/-- 第 3 题的区域 $D$：由曲线 $y=\ln\sqrt{x-1}$（$x>1$）、直线 $x=5$ 与 $x$ 轴围成。 -/
noncomputable def regionD : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 < p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ curve3 p.1}

end

end awesome_exams.ma117.final.y2020_fall.p3
