module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-5 的给定对象

原题面：设随机变量 $X$ 和 $Y$ 独立，且分别服从泊松分布
$X\sim P(\lambda_1)$、$Y\sim P(\lambda_2)$。
(1) 求 $X$ 和 $Y$ 的联合频率函数；
(2) 求条件概率 $P(X=k\mid X+Y=n)$，其中 $n\ge k$ 是非负整数。

独立核算与答案：由独立性，
$$P(X=k,Y=j)=P(X=k)P(Y=j)
=e^{-(\lambda_1+\lambda_2)}
\frac{\lambda_1^k\lambda_2^j}{k!\,j!}.$$
又 $X+Y\sim P(\lambda_1+\lambda_2)$（当 $\lambda_1+\lambda_2>0$），故当
$0\le k\le n$ 时
$$P(X=k\mid X+Y=n)
=\frac{e^{-(\lambda_1+\lambda_2)}
  \lambda_1^k\lambda_2^{n-k}/(k!(n-k)!)}
 {e^{-(\lambda_1+\lambda_2)}(\lambda_1+\lambda_2)^n/n!}
=\binom nk\left(\frac{\lambda_1}{\lambda_1+\lambda_2}\right)^k
\left(\frac{\lambda_2}{\lambda_1+\lambda_2}\right)^{n-k}.$$

建模约定：`poissonPair35 λ1 λ2` 为两个 `poissonMeasure` 的乘积测度；
`jointPMF35`、`condPMF35` 为上述闭式表达式；`condProb35` 为按质量函数
计算的条件概率。`poissonMeasure` 的第二参数类型为 `ℝ≥0`。
-/

/-- 独立泊松变量 $X\sim P(\lambda_1),Y\sim P(\lambda_2)$ 的联合测度。 -/
noncomputable def poissonPair35 (lam1 lam2 : ℝ≥0) : Measure (ℕ × ℕ) :=
  (ProbabilityTheory.poissonMeasure lam1).prod
    (ProbabilityTheory.poissonMeasure lam2)

/-- 联合质量函数
$P(X=k,Y=j)=e^{-(\lambda_1+\lambda_2)}
\lambda_1^k\lambda_2^j/(k!j!)$。 -/
noncomputable def jointPMF35 (lam1 lam2 : ℝ≥0) (k j : ℕ) : ℝ :=
  Real.exp (-((lam1 : ℝ) + (lam2 : ℝ))) *
      (lam1 : ℝ) ^ k * (lam2 : ℝ) ^ j /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- 条件概率公式
$\binom nk\left(\frac{\lambda_1}{\lambda_1+\lambda_2}\right)^k
\left(\frac{\lambda_2}{\lambda_1+\lambda_2}\right)^{n-k}$。 -/
noncomputable def condPMF35 (lam1 lam2 : ℝ≥0) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) *
    ((lam1 : ℝ) / ((lam1 : ℝ) + (lam2 : ℝ))) ^ k *
    ((lam2 : ℝ) / ((lam1 : ℝ) + (lam2 : ℝ))) ^ (n - k)

/-- 条件概率 $P(X=k\mid X+Y=n)$。 -/
noncomputable def condProb35 (lam1 lam2 : ℝ≥0) (n k : ℕ) : ℝ :=
  (poissonPair35 lam1 lam2).real
      {p : ℕ × ℕ | p.1 = k ∧ p.1 + p.2 = n} /
    (poissonPair35 lam1 lam2).real
      {p : ℕ × ℕ | p.1 + p.2 = n}

end

end awesome_exams.ma212.midterm.y2025_spring.p3_5
