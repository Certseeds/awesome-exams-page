module

public import awesome_exams.ma212.final.y2022_spring.p2_10.defs
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_10

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-10

题面：考虑两个总体 $N(\mu_1,\sigma_1^2)$、$N(\mu_2,\sigma_2^2)$ 的假设问题
$H_0:\sigma_1^2\le\sigma_2^2$，$H_1:\sigma_1^2>\sigma_2^2$。
在各总体中分别抽取容量为 $m=21$、$n=27$ 的样本，$S_1^2,S_2^2$ 分别为样本方差，
且两组样本相互独立。则当 $\sigma_1^2=\sigma_2^2$ 时，统计量
$\frac{S_1^2}{S_2^2}\sim$ $\underline{\quad\quad\quad}$（请写出分布类型及参数）。

独立核算：当 $\sigma_1^2=\sigma_2^2=\sigma^2$ 时，
$$
\frac{(m-1)S_1^2}{\sigma^2}\sim\chi^2(m-1)=\chi^2(20),\qquad
\frac{(n-1)S_2^2}{\sigma^2}\sim\chi^2(n-1)=\chi^2(26),
$$
且二者独立。因此
$$
\frac{S_1^2}{S_2^2}
=\frac{\chi^2(20)/20}{\chi^2(26)/26}
\sim F(20,26).
$$

答案：自由度为 $(20,26)$ 的 $F$ 分布，即 $F(20,26)$。
-/

/-- 第 2-10 题：在两总体方差相等的条件下，独立样本方差比
$S_1^2/S_2^2$ 服从 $F(20,26)$ 分布。 -/
abbrev p2_10_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ1 μ2 : ℝ) (v : ℝ≥0)
    (X : Fin 21 → Ω → ℝ) (Y : Fin 27 → Ω → ℝ),
    (∀ i : Fin 21, HasLaw (X i) (gaussianReal μ1 v) P) →
    (∀ j : Fin 27, HasLaw (Y j) (gaussianReal μ2 v) P) →
    iIndepFun (allSample10 X Y) P →
    0 < (v : ℝ) →
    HasLaw (fun ω => sampleVar 21 X ω / sampleVar 27 Y ω) (fMeasure 20 26) P

end

end awesome_exams.ma212.final.y2022_spring.p2_10
