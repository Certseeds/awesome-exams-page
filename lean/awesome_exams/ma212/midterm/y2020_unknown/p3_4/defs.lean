module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-4 的给定对象

题面：设随机变量 $X,Y$ 分别服从泊松分布 $X\sim P(\lambda_1)$、
$Y\sim P(\lambda_2)$，且 $X,Y$ 相互独立。
(1) 求 $X,Y$ 的联合分布律；
(2) 求条件概率 $P(X=k\mid X+Y=n)$，其中 $n\ge k$ 为非负整数。

答案：独立泊松分布满足
$$P(X=k,Y=j)=P(X=k)P(Y=j)
=e^{-(\lambda_1+\lambda_2)}
\frac{\lambda_1^k\lambda_2^j}{k!\,j!}.$$
在 $X+Y=n$ 条件下，
$$P(X=k\mid X+Y=n)
=\frac{e^{-(\lambda_1+\lambda_2)}
  \lambda_1^k\lambda_2^{n-k}/(k!(n-k)!)}
 {e^{-(\lambda_1+\lambda_2)}(\lambda_1+\lambda_2)^n/n!}
=\binom nk\left(\frac{\lambda_1}{\lambda_1+\lambda_2}\right)^k
\left(\frac{\lambda_2}{\lambda_1+\lambda_2}\right)^{n-k}.$$
条件概率公式的分母 $P(X+Y=n)>0$ 要求 $\lambda_1+\lambda_2>0$。
-/

/-- 独立泊松变量 $X\sim P(\lambda_1),Y\sim P(\lambda_2)$ 的联合测度。 -/
noncomputable def poissonPair34 (lam1 lam2 : ℝ≥0) : Measure (ℕ × ℕ) :=
  (ProbabilityTheory.poissonMeasure lam1).prod (ProbabilityTheory.poissonMeasure lam2)

/-- 联合分布律
$P(X=k,Y=j)=e^{-(\lambda_1+\lambda_2)}\lambda_1^k\lambda_2^j/(k!j!)$。 -/
noncomputable def jointPMF34 (lam1 lam2 : ℝ≥0) (k j : ℕ) : ℝ :=
  Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) * (lam1 : ℝ) ^ k * (lam2 : ℝ) ^ j /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- 条件概率公式
$\binom nk\left(\frac{\lambda_1}{\lambda_1+\lambda_2}\right)^k
\left(\frac{\lambda_2}{\lambda_1+\lambda_2}\right)^{n-k}$。 -/
noncomputable def condPMF34 (lam1 lam2 : ℝ≥0) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((lam1 : ℝ) / ((lam1 : ℝ) + (lam2 : ℝ))) ^ k *
    ((lam2 : ℝ) / ((lam1 : ℝ) + (lam2 : ℝ))) ^ (n - k)

/-- 条件概率 $P(X=k\mid X+Y=n)$。 -/
noncomputable def condProb34 (lam1 lam2 : ℝ≥0) (n k : ℕ) : ℝ :=
  (poissonPair34 lam1 lam2).real {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} /
    (poissonPair34 lam1 lam2).real {p : ℕ × ℕ | p.1 + p.2 = n}

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_4
