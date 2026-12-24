module

public import Mathlib.Probability.Distributions.Binomial

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_6

open MeasureTheory ProbabilityTheory
open scoped unitInterval

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-6 的给定对象

题面：已知随机变量 $X$ 服从二项分布 $b(n,p)$，且 $E(X)=2.4$，
$D(X)=1.44$，则二项分布的参数 $n=$ $\underline{\quad\quad\quad}$，
$p=$ $\underline{\quad\quad\quad}$。

这里用 Mathlib 的二项分布测度 `binomial n p`（取值于 $\mathbb N$），
并把 $b(n,p)$ 的期望与方差定义为相应积分。
-/

/-- 二项分布 $b(n,p)$ 的期望 $E(X)$。 -/
noncomputable def mean26 (n : ℕ) (p : I) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂(binomial n p)

/-- 二项分布 $b(n,p)$ 的方差 $D(X)=E[(X-E X)^2]$。 -/
noncomputable def variance26 (n : ℕ) (p : I) : ℝ :=
  ∫ k : ℕ, ((k : ℝ) - mean26 n p) ^ 2 ∂(binomial n p)

end

end awesome_exams.ma212.final.y2022_spring.p2_6
