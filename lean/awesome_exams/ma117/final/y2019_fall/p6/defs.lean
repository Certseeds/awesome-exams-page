module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p6

@[expose] public section

/-!
# MA117 2019 秋 期末 第 6 题

题面：曲线 $x^{2/3}+y^{2/3}=1$ 是星形线（astroid）。求该曲线绕 $x$ 轴
旋转所得曲面的面积。

计算：上半支为 $y(x)=(1-x^{2/3})^{3/2}$，$x\in[-1,1]$。由关于 $y$ 轴的
对称性，旋转曲面面积为
$$S=2\int_0^1 2\pi\,y(x)\sqrt{1+(y'(x))^2}\,dx.$$
在 $(0,1)$ 上 $y'(x)=-x^{-1/3}(1-x^{2/3})^{1/2}$，从而
$\sqrt{1+(y')^2}=x^{-1/3}$，且
$\int_0^1 y(x)x^{-1/3}\,dx=3/5$，故 $S=12\pi/5$。

形式化约定：
- `astroidY x` 表示 $y(x)=(1-|x|^{2/3})^{3/2}$，实指数幂用 `Real.rpow`；
- 曲面面积公式用 `deriv astroidY` 写入积分；
- 在 $x=0$ 处 `astroidY` 不可微（`deriv` 按 Mathlib 约定取 $0$），
  但该点为单点零测集，不影响区间积分值；在 $(0,1)$ 上导数公式成立。
-/

/-- 星形线上半支函数 $y(x)=(1-|x|^{2/3})^{3/2}$（$x\in[-1,1]$）。 -/
noncomputable def astroidY (x : ℝ) : ℝ :=
  Real.rpow (1 - Real.rpow |x| (2 / 3 : ℝ)) (3 / 2 : ℝ)

end

end awesome_exams.ma117.final.y2019_fall.p6
