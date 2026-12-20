module

public import awesome_exams.ma117.final.y2015_fall.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2015 秋 期末 第 7 题（隐函数求导）

原题面：若 $y=y(x)$ 是由方程
$$\arctan\frac yx=\ln\sqrt{x^2+y^2}$$
所确定的隐函数，求 $dy/dx$。

答案：
$$\frac{dy}{dx}=\frac{x+y}{x-y}.$$

计算：两边对 $x$ 求导，左边
$$\frac{d}{dx}\arctan\frac yx
  =\frac{1}{1+(y/x)^2}\cdot\frac{xy'-y}{x^2}
  =\frac{xy'-y}{x^2+y^2},$$
右边
$$\frac{d}{dx}\ln\sqrt{x^2+y^2}
  =\frac{x+yy'}{x^2+y^2}.$$
令二者相等得 $xy'-y=x+yy'$，即 $(x-y)y'=x+y$，当 $x\ne y$ 时
$$y'=\frac{x+y}{x-y}.$$

形式化约定：
- 隐函数方程定义在 `defs.lean` 的 `rel7 x y`（含 $x\ne0$，保证 $y/x$ 有意义）；
- 把 $y=y(x)$ 看作 `y : ℝ → ℝ`，假设它在 $x$ 的某个邻域内满足方程
  （`∀ᶠ t in 𝓝 x, rel7 t (y t)`），并在 $x$ 处可导（`HasDerivAt y dy x`）；
- 因 `rel7` 含有 $x\ne0$，邻域条件自动保证 $x\ne0$；
- 公式分母 $x-y$ 要求 $x\ne y(x)$，在 `x ≠ y x` 前提下断言
  `dy = (x + y x) / (x - y x)`；
- 当 $x=y$ 时隐函数曲线可能有竖直切线（该点处 $\frac{\partial F}{\partial y}=0$），
  不在本命题范围内。
-/

/-- 第 7 题：对满足隐函数方程 $\arctan(y/x)=\ln\sqrt{x^2+y^2}$ 的可导函数
$y:\mathbb{R}\to\mathbb{R}$，若其在 $x$ 的邻域内满足方程且 $x\ne y(x)$，
则 $y'(x)=\dfrac{x+y(x)}{x-y(x)}$。 -/
abbrev p7_stmt : Prop :=
  ∀ (y : ℝ → ℝ) (x dy : ℝ),
    (∀ᶠ t in 𝓝 x, rel7 t (y t)) →
    HasDerivAt y dy x →
    x ≠ y x →
    dy = (x + y x) / (x - y x)

end

end awesome_exams.ma117.final.y2015_fall.p7
