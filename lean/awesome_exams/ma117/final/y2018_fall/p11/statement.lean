module

public import awesome_exams.ma117.final.y2018_fall.p11.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p11

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第十一题（弧长）

原题面：Find the length of the curve
$y=\ln\dfrac{e^x-1}{e^x+1}$ from $x=\ln2$ to $x=\ln3$.

计算：对 $x>0$，
$$y'=\frac{2e^x}{e^{2x}-1}=\frac{1}{\sinh x}.$$
弧长公式为
$$L=\int_{\ln2}^{\ln3}\sqrt{1+(y')^2}\,dx.$$
由于
$$1+(y')^2
  =1+\frac{4}{(e^x-e^{-x})^2}
  =\frac{(e^x+e^{-x})^2}{(e^x-e^{-x})^2},$$
且 $x>0$ 时 $e^x>e^{-x}$，故
$$\sqrt{1+(y')^2}=\frac{e^x+e^{-x}}{e^x-e^{-x}}
  =\frac{d}{dx}\ln(e^x-e^{-x}).$$
于是
$$L=\Bigl[\ln(e^x-e^{-x})\Bigr]_{\ln2}^{\ln3}
  =\ln\frac{3-\frac13}{2-\frac12}
  =\ln\frac{8/3}{3/2}
  =\ln\frac{16}{9}.$$

形式化约定：

- 曲线与其导数公式定义在 `defs.lean` 的 `y`、`yDeriv` 中；
- 命题第一部分断言在开区间 $(\ln2,\ln3)$ 上
  `HasDerivAt y (yDeriv x) x`；
- 命题第二部分把弧长写成标准区间积分
  `∫ x in (Real.log 2)..(Real.log 3), Real.sqrt (1 + (yDeriv x)^2)`，
  并断言其值为 `Real.log (16 / 9)`。
-/

/-- 第 11 题：曲线 $y=\ln\frac{e^x-1}{e^x+1}$ 在 $[\ln2,\ln3]$ 上的弧长为
$\int_{\ln2}^{\ln3}\sqrt{1+(y')^2}\,dx=\ln\dfrac{16}{9}$。 -/
abbrev p11_stmt : Prop :=
  (∀ x : ℝ, x ∈ Set.Ioo (Real.log 2) (Real.log 3) →
    HasDerivAt y (yDeriv x) x) ∧
  (∫ x in (Real.log 2)..(Real.log 3), Real.sqrt (1 + (yDeriv x) ^ 2))
    = Real.log (16 / 9)

end

end awesome_exams.ma117.final.y2018_fall.p11
