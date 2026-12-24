module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-9 的给定对象

原题面：设随机变量 $X_1,X_2,\cdots,X_n,\cdots$ 相互独立，且 $X_i$ 的密度函数为
$$f(x)=\begin{cases}\frac12 e^{-\frac x2},&x\ge0,\\0,&x<0,\end{cases}$$
则当 $n$ 充分大时，随机变量 $Z_n=\frac1n\sum_{i=1}^n X_i$ 的概率分布近似服从
______（请写出分布类型及其参数）。

独立核算：此即速率参数 $\frac12$ 的指数分布 $E(1/2)$（也即
$\Gamma(1,1/2)$），其均值 $E(X_i)=2$，方差 $D(X_i)=4$。由独立同分布中心
极限定理，
$$\frac{\sqrt n\,(Z_n-2)}{2}\ \xrightarrow{d}\ N(0,1),$$
即当 $n$ 充分大时 $Z_n$ 近似服从正态分布 $N(2,\frac4n)$。
答案：正态分布 $N(2,\frac4n)$。
-/

/-- 速率参数为 $\frac12$ 的指数分布测度，密度为
$\frac12 e^{-x/2}$（$x\ge 0$）。 -/
noncomputable def expRateHalf : Measure ℝ :=
  ProbabilityTheory.expMeasure (1 / 2)

instance : IsProbabilityMeasure expRateHalf :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)

end

end awesome_exams.ma212.final.y2021_fall.p2_9
