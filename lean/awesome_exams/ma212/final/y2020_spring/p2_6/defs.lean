module

public import Mathlib.Probability.Distributions.Binomial

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_6

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- 二项分布 $b(n,p)$ 下随机变量 $X$ 的期望 $E(X)$。 -/
noncomputable def mean26 (n : ℕ) (p : I) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂(binomial n p)

/-- 二项分布 $b(n,p)$ 下随机变量 $X$ 的方差 $D(X)=E[(X-E X)^2]$。 -/
noncomputable def variance26 (n : ℕ) (p : I) : ℝ :=
  ∫ k : ℕ, ((k : ℝ) - mean26 n p) ^ 2 ∂(binomial n p)

end

end awesome_exams.ma212.final.y2020_spring.p2_6
