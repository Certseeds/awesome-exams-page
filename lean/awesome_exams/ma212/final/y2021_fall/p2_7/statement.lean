module

public import awesome_exams.ma212.final.y2021_fall.p2_7.defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-7

原题面：假设 $X,X_1,X_2,\cdots,X_{10}$ 是来自正态总体 $N(0,\sigma^2)$ 的样本，
$Y^2=\frac1{10}\sum_{i=1}^{10}X_i^2$，则 $X/Y$ 服从的分布及参数为 ______。

独立核算与答案：$X/\sigma$ 与 $X_i/\sigma$ 独立同分布于 $N(0,1)$，
故 $X/\sigma\sim N(0,1)$，$\sum_{i=1}^{10}(X_i/\sigma)^2\sim\chi^2(10)$，
且二者相互独立。于是
$$\frac{X}{Y}
=\frac{X/\sigma}{\sqrt{\frac1{10}\sum_{i=1}^{10}(X_i/\sigma)^2}}
\sim t(10),$$
即 $X/Y\sim t(10)$（学生 $t$ 分布，自由度 $10$）。

命题 `p2_7_stmt` 断言：对任意 $\sigma>0$ 及独立同分布
$N(0,\sigma^2)$ 的 $11$ 个样本，上述比率服从自由度为 $10$ 的 $t$ 分布。
-/

/-- 2-7 题：$X/Y\sim t(10)$。 -/
abbrev p2_7_stmt : Prop :=
  ∀ (σ : ℝ), 0 < σ →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Fin 11 → Ω → ℝ),
    iIndepFun Z P →
    (∀ i : Fin 11, HasLaw (Z i) (gaussianReal 0 (normalVariance σ)) P) →
    HasLaw (ratio27 Z) (studentTMeasure 10) P

end

end awesome_exams.ma212.final.y2021_fall.p2_7
