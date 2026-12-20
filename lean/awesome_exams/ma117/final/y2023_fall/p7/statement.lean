module

public import awesome_exams.ma117.final.y2023_fall.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p7

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 第七题（积分计算）

原题面：计算积分
- 7-1：$\displaystyle\int_0^{\frac{\pi}{2}}\sin^2x\cos^3x\,dx$；
- 7-2：$\displaystyle\int_1^{+\infty}\frac{\ln x}{x^2}\,dx$；
- 7-3：$\displaystyle\int\frac{x^2-2x+5}{(x^2+1)(x-1)^2}\,dx$；
- 7-4：$\displaystyle\int_{-\frac{\pi}{4}}^{\frac{\pi}{4}}
  \frac{|x|}{1+\sin x}\,dx$。

各题计算：
- 7-1：令 $u=\sin x$，$\cos^3x\,dx=(1-u^2)\,du$，
  $$\int_0^{\pi/2}\sin^2x\cos^3x\,dx
    =\int_0^1(u^2-u^4)\,du
    =\frac13-\frac15=\frac{2}{15}.$$
- 7-2：分部积分得原函数
  $$-\frac{\ln x+1}{x},\qquad
  \int_1^{R}\frac{\ln x}{x^2}\,dx
    =1-\frac{\ln R+1}{R}\to1\quad(R\to+\infty).$$
- 7-3：部分分式分解
  $$\frac{x^2-2x+5}{(x^2+1)(x-1)^2}
    =\frac{2x+1}{x^2+1}-\frac2{x-1}+\frac2{(x-1)^2},$$
  逐项积分得原函数
  $$\ln(x^2+1)+\arctan x-2\ln|x-1|-\frac2{x-1}+C,$$
  定义域 $x\ne1$。
- 7-4：利用 $|x|$ 为偶函数，将 $x$ 与 $-x$ 配对：
  $$\frac{x}{1+\sin x}+\frac{x}{1-\sin x}
    =x\cdot\frac{2}{1-\sin^2x}
    =2x\sec^2x,$$
  故
  $$\int_{-\pi/4}^{\pi/4}\frac{|x|}{1+\sin x}\,dx
    =\int_0^{\pi/4}2x\sec^2x\,dx
    =\Bigl[2x\tan x+2\ln\cos x\Bigr]_0^{\pi/4}
    =\frac\pi2-\ln2.$$

形式化约定：
- 被积函数与 7-3 原函数定义在 `defs.lean` 中；
- 7-1、7-4 为定积分等式（`∫ x in a..b`）；
- 7-2 为反常积分，以部分积分当 $r\to+\infty$ 的极限等于 $1$ 陈述；
- 7-3 为不定积分，以 `HasDerivAt antideriv7_3 (integrand7_3 x) x`
  对所有 $x\ne1$ 验证原函数，任意常数 $C$ 省略；
- `p7_stmt` 为四小问的合取。
-/

/-- 第 7-1 题：$\displaystyle\int_0^{\pi/2}\sin^2x\cos^3x\,dx=\frac{2}{15}$。 -/
abbrev p7_1_stmt : Prop :=
  (∫ x in (0 : ℝ)..(Real.pi / 2), integrand7_1 x) = 2 / 15

/-- 第 7-2 题：
$\displaystyle\int_1^{+\infty}\frac{\ln x}{x^2}\,dx=1$。 -/
abbrev p7_2_stmt : Prop :=
  Tendsto (fun r : ℝ => ∫ x in (1 : ℝ)..r, integrand7_2 x)
    atTop (𝓝 (1 : ℝ))

/-- 第 7-3 题：`antideriv7_3` 在 $x\ne1$ 上是
$\dfrac{x^2-2x+5}{(x^2+1)(x-1)^2}$ 的原函数。 -/
abbrev p7_3_stmt : Prop :=
  ∀ x : ℝ, x ≠ 1 →
    HasDerivAt antideriv7_3 (integrand7_3 x) x

/-- 第 7-4 题：
$\displaystyle\int_{-\pi/4}^{\pi/4}\frac{|x|}{1+\sin x}\,dx
=\frac{\pi}{2}-\ln2$。 -/
abbrev p7_4_stmt : Prop :=
  (∫ x in (-Real.pi / 4)..(Real.pi / 4), integrand7_4 x) =
    Real.pi / 2 - Real.log 2

/-- 第七题：四个积分（7-1、7-2、7-3、7-4）的结论同时成立。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt ∧ p7_3_stmt ∧ p7_4_stmt

end

end awesome_exams.ma117.final.y2023_fall.p7
