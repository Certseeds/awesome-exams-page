module

public import awesome_exams.ma212.final.y2022_spring.p2_9.defs
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-9

题面：设 $X_1,X_2,\cdots,X_n\ (n\ge 2)$ 为来自总体 $X\sim N(0,1)$ 的样本，
$\bar X$ 和 $S^2$ 分别为样本均值和样本方差，则
$$\frac{(n-1)X_1^2}{\sum_{i=2}^n X_i^2}$$
服从的分布为 $\underline{\quad\quad\quad}$（请写出分布类型及其参数）。

独立核算：由 $X_i$ 独立同分布于 $N(0,1)$，
$X_1^2\sim\chi^2(1)$，$\sum_{i=2}^n X_i^2\sim\chi^2(n-1)$，
且二者独立。按 $F$ 分布定义
$$
F(d_1,d_2)=\frac{\chi^2(d_1)/d_1}{\chi^2(d_2)/d_2},
$$
取 $d_1=1$、$d_2=n-1$，得到
$$
\frac{(n-1)X_1^2}{\sum_{i=2}^n X_i^2}
=\frac{X_1^2/1}{\left(\sum_{i=2}^n X_i^2\right)/(n-1)}
\sim F(1,n-1).
$$

答案：自由度为 $(1,n-1)$ 的 $F$ 分布，即 $F(1,n-1)$。
-/

/-- 第 2-9 题：对来自 $N(0,1)$ 的独立样本（$n\ge 2$），统计量
$\dfrac{(n-1)X_1^2}{\sum_{i=2}^n X_i^2}$ 服从 $F(1,n-1)$ 分布。 -/
abbrev p2_9_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 2 ≤ n → ∀ (X : ℕ → Ω → ℝ),
    (∀ i : ℕ, HasLaw (X i) (gaussianReal 0 1) P) →
    iIndepFun X P →
    HasLaw
      (fun ω =>
        ((n : ℝ) - 1) * (X 0 ω) ^ 2 /
          ∑ i ∈ Finset.range (n - 1), (X (i + 1) ω) ^ 2)
      (fMeasure 1 ((n : ℝ) - 1)) P

end

end awesome_exams.ma212.final.y2022_spring.p2_9
