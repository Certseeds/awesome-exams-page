module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import awesome_exams.ma212.final.y2022_spring.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_8

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-8

题面：设 $X_1,X_2,X_3,X_4$ 为来自总体 $X\sim N(1,\sigma^2)$ 的样本，
则统计量
$$T=\frac{X_1-X_2}{|X_3+X_4-2|}$$
的分布为 $\underline{\quad\quad\quad}$（请写出分布类型及其参数）。

独立核算：$X_1-X_2\sim N(0,2\sigma^2)$，
$X_3+X_4-2=(X_3-1)+(X_4-1)\sim N(0,2\sigma^2)$，且二者独立。
于是
$$
\frac{X_1-X_2}{\sigma\sqrt2}\sim N(0,1),\qquad
\frac{X_3+X_4-2}{\sigma\sqrt2}\sim N(0,1)
$$
相互独立。分子分母同时除以 $\sigma\sqrt2$ 后不改变比值，故
$$
T=\frac{(X_1-X_2)/(\sigma\sqrt2)}{|(X_3+X_4-2)/(\sigma\sqrt2)|}
=\frac{Z}{|W|},
$$
其中 $Z,W$ 独立同分布于 $N(0,1)$。$W^2\sim\chi^2(1)$，按 $t$ 分布定义
$\frac{Z}{\sqrt{W^2/1}}\sim t(1)$；而 $t(1)$ 正是标准柯西分布
（位置参数 $0$、尺度参数 $1$）。

答案：自由度为 $1$ 的 $t$ 分布（即标准柯西分布 $t(1)$）。
-/

/-- 第 2-8 题：在正态样本独立且 $\sigma^2>0$ 的条件下，
统计量 $T$ 服从自由度为 $1$ 的 $t$ 分布（标准柯西分布
`cauchyMeasure 0 1`）。 -/
abbrev p2_8_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v : ℝ≥0) (X : Fin 4 → Ω → ℝ),
    (∀ i : Fin 4, HasLaw (X i) (gaussianReal 1 v) P) →
    iIndepFun X P →
    0 < (v : ℝ) →
    HasLaw (stat8 X) (cauchyMeasure 0 1) P

end

end awesome_exams.ma212.final.y2022_spring.p2_8
