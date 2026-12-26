module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-4

原题面：设随机变量 $X$ 服从参数为 $\lambda$ 的泊松分布，
且 $P\{X=4\}=P\{X=3\}$，求 $\lambda$ 的值。

独立核算与答案：由泊松分布单点概率公式
$P(X=k)=e^{-\lambda}\lambda^k/k!$，条件化为
$\lambda^4/4!=\lambda^3/3!$；在 $\lambda>0$ 下得 $\lambda=4$。
（$\lambda=0$ 时退化为单点分布，概率条件平凡成立，
故命题以 $\lambda>0$ 排除。）
-/

/-- 填空题 2-4：对正参数 $\lambda$，泊松分布满足
$P(X=4)=P(X=3)$ 时 $\lambda=4$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ lam : ℝ≥0, 0 < (lam : ℝ) →
    (poissonMeasure lam).real ({4} : Set ℕ) =
      (poissonMeasure lam).real ({3} : Set ℕ) →
    (lam : ℝ) = 4

end

end awesome_exams.ma212.midterm.y2022_fall.p2_4
