module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-5 题（选择题）的给定对象

原题面（经核对原卷，被积函数为 $t f(t)$，$F(0)=0$）：设 $a<0<b$，
$f$ 在 $(a,b)$ 上连续，定义
$$F(x)=\begin{cases}\dfrac{\int_0^x t f(t)\,dt}{x},&x\ne0,\\ 0,&x=0.\end{cases}$$
下列哪个说法一定正确？
(A) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 不连续；
(B) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 连续；
(C) $F$ 在 $(a,b)$ 上不可导且 $F$ 在 $x=0$ 连续；
(D) 以上说法都不对。

正确选项为 **(B)**。证明思路：
记 $G(x)=\int_0^x t f(t)\,dt$，则 $G$ 在 $(a,b)$ 上可导，$G(0)=0$ 且 $G'(x)=x f(x)$。
当 $x\ne0$ 时 $F(x)=G(x)/x$ 可导，且
$$F'(x)=\frac{x\cdot x f(x)-G(x)}{x^2}
=f(x)-\frac{G(x)}{x^2}=\frac{1}{x^2}\int_0^x t(f(x)-f(t))\,dt.$$
由 $f$ 在 $0$ 连续，对任意 $\varepsilon>0$，当 $|x|$ 充分小时 $|f(t)-f(0)|<\varepsilon$
（$t\in[0,x]$），从而
$$\left|\frac{G(x)}{x^2}-\frac{f(0)}{2}\right|
=\frac{1}{x^2}\left|\int_0^x t(f(t)-f(0))\,dt\right|
\le\frac{\varepsilon}{x^2}\cdot\frac{x^2}{2}=\frac{\varepsilon}{2},$$
即 $\lim_{x\to0}\frac{G(x)}{x^2}=\frac{f(0)}{2}$。于是
$\lim_{x\to0}F'(x)=f(0)-\frac{f(0)}{2}=\frac{f(0)}{2}$。
另一方面由导数定义
$$F'(0)=\lim_{x\to0}\frac{F(x)-F(0)}{x}
=\lim_{x\to0}\frac{G(x)}{x^2}=\frac{f(0)}{2},$$
故 $F'(x)\to F'(0)$，$F'$ 在 $0$ 连续，且 $F$ 在 $(a,b)$ 上处处可导。因此 (B) 恒成立，
(A)(C) 恒不成立。

形式化约定：`OptionA1_5`、`OptionB1_5`、`OptionC1_5` 分别编码 (A)(B)(C)；
`p1_5_stmt` 断言对任意 $a<0<b$ 与任意连续 $f$，(B) 成立且 (A)、(C) 不成立
（即选中 `(B)`）。
-/

/-- 第 1-5 题的函数 $F$：$x\ne0$ 时为 $\frac1x\int_0^x t f(t)\,dt$，$x=0$ 时为 $0$。 -/
noncomputable def F1_5 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (∫ t in (0 : ℝ)..x, t * f t) / x

/-- 选项 (A)：$F$ 在 $(a,b)$ 上可导且 $F'$ 在 $0$ 不连续。 -/
def OptionA1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ¬ ContinuousAt (deriv (F1_5 f)) 0

/-- 选项 (B)：$F$ 在 $(a,b)$ 上可导且 $F'$ 在 $0$ 连续。 -/
def OptionB1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ContinuousAt (deriv (F1_5 f)) 0

/-- 选项 (C)：$F$ 在 $(a,b)$ 上不可导且 $F$ 在 $0$ 连续。 -/
def OptionC1_5 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ¬ (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (F1_5 f) x) ∧
    ContinuousAt (F1_5 f) 0

end

end awesome_exams.ma117.final.y2022_fall.p1_5
