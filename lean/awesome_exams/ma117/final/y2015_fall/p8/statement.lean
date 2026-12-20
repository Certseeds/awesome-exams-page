module

public import awesome_exams.ma117.final.y2015_fall.p8.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p8

@[expose] public section

/-!
# MA117 2015 秋 期末 第 8 题（计算题）

原题面：
$$\int(\arctan e^x)\cdot e^{2x}\,dx.$$

计算：分部积分，取 $u=\arctan(e^x)$、$dv=e^{2x}dx$，则
$v=\dfrac12 e^{2x}$、$du=\dfrac{e^x}{1+e^{2x}}dx$，
$$\int e^{2x}\arctan(e^x)\,dx
  =\frac12 e^{2x}\arctan(e^x)
    -\frac12\int\frac{e^{3x}}{1+e^{2x}}\,dx.$$
令 $t=e^x$，则
$$\int\frac{e^{3x}}{1+e^{2x}}\,dx
  =\int\frac{t^2}{1+t^2}\,dt
  =t-\arctan t,$$
所以原积分为
$$\frac12 e^{2x}\arctan(e^x)-\frac12 e^x
  +\frac12\arctan(e^x)+C
  =\frac{e^{2x}+1}{2}\arctan(e^x)-\frac12 e^x+C.$$
求导验证：
$$\left(\frac{e^{2x}+1}{2}\arctan(e^x)-\frac12 e^x\right)'
  =e^{2x}\arctan(e^x)+\frac12 e^x-\frac12 e^x
  =e^{2x}\arctan(e^x).$$

形式化约定：
- 被积函数与原函数定义在 `defs.lean` 的 `integrand8`、`antideriv8`；
- 不定积分用验证原函数编码为 `HasDerivAt antideriv8 (integrand8 x) x`；
- 全实轴无奇点，故命题对一切 $x\in\mathbb{R}$ 成立；任意常数 $C$ 省略。
-/

/-- 第 8 题：对一切实数 $x$，
$\dfrac{e^{2x}+1}{2}\arctan(e^x)-\dfrac12 e^x$ 是
$(\arctan e^x)e^{2x}$ 的原函数。 -/
abbrev p8_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt antideriv8 (integrand8 x) x

end

end awesome_exams.ma117.final.y2015_fall.p8
