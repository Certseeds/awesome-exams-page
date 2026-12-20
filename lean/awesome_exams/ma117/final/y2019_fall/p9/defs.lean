module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p9

@[expose] public section

/-!
# MA117 2019 秋 期末 第 9 题

题面：计算下列积分：
(1) $\displaystyle\int\frac{dx}{\sqrt{1+e^x}}$；
(2) $\displaystyle\int\frac{3x+6}{(x-1)^2(x^2+x+1)}\,dx$；
(3) $\displaystyle\int_{\pi/6}^{\pi/3}\tan^2x\sec x\,dx$；
(4) $\displaystyle\int_{1/2}^{3/2}\frac{dx}{\sqrt{|x-x^2|}}$。

各题精确结论与形式化约定：
- (1) 取原函数
  $F_1(x)=\ln\frac{\sqrt{1+e^x}-1}{\sqrt{1+e^x}+1}$；
  命题表达为在 $\mathbb{R}$ 上 `HasDerivAt F1 (1/√(1+e^x)) x`。
- (2) 部分分式分解：
  $\frac{3x+6}{(x-1)^2(x^2+x+1)}
  =-\frac2{x-1}+\frac3{(x-1)^2}+\frac{2x+1}{x^2+x+1}$，
  取原函数
  $F_2(x)=-2\ln|x-1|-\frac3{x-1}+\ln(x^2+x+1)$；
  命题表达为对所有 $x\ne1$ 有
  `HasDerivAt F2 (integrand) x`。
- (3) 用 $\int\tan^2x\sec x\,dx
  =\frac12\sec x\tan x-\frac12\ln|\sec x+\tan x|$
  或换元 $u=\tan x$，得精确值
  $\sqrt3-\frac13-\frac12\ln(2+\sqrt3)+\frac14\ln3$；
  命题用 `intervalIntegral` 断言该定积分等于此精确值。
- (4) 在 $[1/2,1]$ 与 $[1,3/2]$ 分段去绝对值，分别得
  $\pi/2$ 与 $\ln(2+\sqrt3)$，总值为 $\pi/2+\ln(2+\sqrt3)$；
  命题用 `intervalIntegral` 断言该定积分等于此精确值。
- 题面 (1)(2) 为不定积分，故用原函数导数恒等于被积函数表达；
  (3)(4) 为定积分，用 `intervalIntegral` 直接表达精确值。
-/

/-- 第 9(1) 题的原函数
$\ln\frac{\sqrt{1+e^x}-1}{\sqrt{1+e^x}+1}$。 -/
noncomputable def antideriv9_1 (x : ℝ) : ℝ :=
  Real.log
    ((Real.sqrt (1 + Real.exp x) - 1) / (Real.sqrt (1 + Real.exp x) + 1))

/-- 第 9(2) 题的原函数
$-2\ln|x-1|-\frac3{x-1}+\ln(x^2+x+1)$。 -/
noncomputable def antideriv9_2 (x : ℝ) : ℝ :=
  -2 * Real.log (|x - 1|) - 3 / (x - 1) + Real.log (x ^ 2 + x + 1)

end

end awesome_exams.ma117.final.y2019_fall.p9
