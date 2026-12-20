module

public import awesome_exams.ma117.final.y2018_fall.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p7

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2018 秋 期末 第七题（分段函数的导数与导数连续性）

原题面：
Let
$$h(x)=\left\{\begin{array}{ll}
  x^{\frac{4}{3}}\sin\left(\frac{1}{x^2}\right),&x\ne0,\\
  0,&x=0.
\end{array}\right.$$
- (1) Find the derivative $h'(x)$ for all $-\infty<x<\infty$；
- (2) Is the derivative $h'(x)$ at $x=0$ continuous?

计算：

(1) 记 $p(x)=x^{4/3}=|x|^{4/3}=(x^4)^{1/3}$（实数值，见 `defs.lean` 中
`realPow43`），其导数为 $p'(x)=\frac43 x^{1/3}=\frac43\,\mathrm{cbrt}(x)$
（`realCbrt`）。
- 当 $x\ne0$ 时，由乘积与链式法则
  $$\frac{d}{dx}\sin\frac1{x^2}=\cos\frac1{x^2}\cdot\left(-\frac2{x^3}\right),$$
  故
  $$h'(x)=\frac43\mathrm{cbrt}(x)\sin\frac1{x^2}
    -\frac{2\,|x|^{4/3}\cos(1/x^2)}{x^3}.$$
  对 $x>0$ 即 $h'(x)=\frac43x^{1/3}\sin(1/x^2)-2x^{-5/3}\cos(1/x^2)$。
- 当 $x=0$ 时，由导数定义，
  $$\frac{h(x)-h(0)}{x}=\frac{|x|^{4/3}\sin(1/x^2)}{x},$$
  其绝对值为 $|x|^{1/3}|\sin(1/x^2)|\to0$，故 $h'(0)=0$。

(2) 不连续。虽然 $h'(0)=0$，但当 $x\to0$ 时，
$\frac43\mathrm{cbrt}(x)\sin(1/x^2)\to0$，而
$-\frac{2|x|^{4/3}\cos(1/x^2)}{x^3}
 =-\frac{2\operatorname{sgn}(x)}{|x|^{5/3}}\cos(1/x^2)$
在 $+\infty$ 与 $-\infty$ 之间振荡且无界（例如沿 $1/x^2=2k\pi$ 与
$1/x^2=(2k+1)\pi$ 两列点），故 $\lim_{x\to0}h'(x)$ 不存在，
$h'$ 在 $x=0$ 处不连续。

形式化约定：

- 分段函数 $h$ 及辅助实幂函数定义在 `defs.lean` 中；
- 7-1 用 `HasDerivAt h 0 0` 与 $x\ne0$ 时的 `HasDerivAt h (...) x` 合取陈述；
- 7-2 写成 `¬ ContinuousAt (deriv h) 0`（由于 $h$ 处处可导，
  `deriv h` 即 $h'$）。
-/

/-- 7(1)：$h'(0)=0$，且对一切 $x\ne0$，
$$h'(x)=\frac43\,\mathrm{cbrt}(x)\sin\frac1{x^2}
  -\frac{2\,|x|^{4/3}\cos(1/x^2)}{x^3}.$$ -/
abbrev p7_1_stmt : Prop :=
  HasDerivAt h 0 0 ∧
    ∀ x : ℝ, x ≠ 0 →
      HasDerivAt h
        ((4 / 3 : ℝ) * realCbrt x * Real.sin (1 / (x ^ 2)) -
          2 * realPow43 x * Real.cos (1 / (x ^ 2)) / x ^ 3) x

/-- 7(2)：导数 $h'$ 在 $x=0$ 处不连续，即 `¬ ContinuousAt (deriv h) 0`。 -/
abbrev p7_2_stmt : Prop :=
  ¬ ContinuousAt (deriv h) 0

/-- 第七题：两小问结论同时成立。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma117.final.y2018_fall.p7
