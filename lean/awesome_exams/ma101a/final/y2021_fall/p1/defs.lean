module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p1

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 1 题（计算不定积分 1-a~1-d）的给定对象

原题面（一、计算下列不定积分）：

- 1-a：$\int x \ln(1+x^2)\,dx$；
- 1-b：$\int \tan^3 x\,dx$；
- 1-c：$\int \frac{3x^2+6x+11}{(x+1)(x^2+2x+5)}\,dx$；
- 1-d：$\int \sqrt{x^2+1}\,dx$。

下表给出每小题的一个原函数；命题以 `HasDerivAt` 断言该函数的导数等于被积函数
（原函数可相差常数，故用“某个原函数满足导数公式”表达不定积分结果）。

- 1-a：$F_a(x)=\frac12(1+x^2)\ln(1+x^2)-\frac{x^2}{2}$；
- 1-b：$F_b(x)=\frac12\tan^2 x+\ln|\cos x|$，定义域要求 $\cos x\ne0$；
- 1-c：$F_c(x)=2\ln|x+1|+\frac12\ln(x^2+2x+5)$，定义域要求 $x\ne-1$
  （第二项真数 $(x+1)^2+4>0$ 恒正）；
- 1-d：$F_d(x)=\frac12\left(x\sqrt{x^2+1}+\ln(x+\sqrt{x^2+1})\right)$，
  对一切实数 $x$ 成立（因为 $x+\sqrt{x^2+1}>0$）。

编码约定：自然对数用 `Real.log`，绝对值用 `|·|`，平方根用 `Real.sqrt`，
正切用 `Real.tan`。注意 Mathlib 的 `Real.log` 在负实数上取 $\ln|x|$，
因此 `Real.log |Real.cos x|` 与 `Real.log (Real.cos x)` 相等。
-/

/-- 1-a 的原函数 $F_a(x)=\frac12(1+x^2)\ln(1+x^2)-\frac{x^2}{2}$。 -/
noncomputable def Fa (x : ℝ) : ℝ :=
  (1 / 2) * (1 + x ^ 2) * Real.log (1 + x ^ 2) - x ^ 2 / 2

/-- 1-b 的原函数 $F_b(x)=\frac12\tan^2 x+\ln|\cos x|$。 -/
noncomputable def Fb (x : ℝ) : ℝ :=
  (1 / 2) * Real.tan x ^ 2 + Real.log |Real.cos x|

/-- 1-c 的原函数 $F_c(x)=2\ln|x+1|+\frac12\ln(x^2+2x+5)$。 -/
noncomputable def Fc (x : ℝ) : ℝ :=
  2 * Real.log |x + 1| + (1 / 2) * Real.log (x ^ 2 + 2 * x + 5)

/-- 1-d 的原函数
$F_d(x)=\frac12\left(x\sqrt{x^2+1}+\ln(x+\sqrt{x^2+1})\right)$。 -/
noncomputable def Fd (x : ℝ) : ℝ :=
  (1 / 2) * (x * Real.sqrt (x ^ 2 + 1) + Real.log (x + Real.sqrt (x ^ 2 + 1)))

end

end awesome_exams.ma101a.final.y2021_fall.p1
