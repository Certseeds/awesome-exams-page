module

public import awesome_exams.ma212.midterm.y2025_spring.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 解答题 3-5

原题面：$X,Y$ 独立，$X\sim P(\lambda_1)$、$Y\sim P(\lambda_2)$。
(1) 求联合频率函数；
(2) 求 $P(X=k\mid X+Y=n)$（$n\ge k\ge0$）。

独立核算与答案：
(1) $P(X=k,Y=j)=e^{-(\lambda_1+\lambda_2)}
\lambda_1^k\lambda_2^j/(k!j!)$；
(2) 当 $\lambda_1+\lambda_2>0$ 时，
$P(X=k\mid X+Y=n)=\binom nk
(\lambda_1/(\lambda_1+\lambda_2))^k
(\lambda_2/(\lambda_1+\lambda_2))^{n-k}$。
-/

/-- 解答题 3-5(1)：联合质量函数等于两个泊松质量函数之积。 -/
abbrev p3_5_1_stmt : Prop :=
  ∀ (lam1 lam2 : ℝ≥0) (k j : ℕ),
    (poissonPair35 lam1 lam2).real
        {p : ℕ × ℕ | p.1 = k ∧ p.2 = j} =
      jointPMF35 lam1 lam2 k j

/-- 解答题 3-5(2)：在 $\lambda_1+\lambda_2>0$ 且 $k\le n$ 下，
条件概率为二项型公式。 -/
abbrev p3_5_2_stmt : Prop :=
  ∀ (lam1 lam2 : ℝ≥0) (n k : ℕ),
    0 < (lam1 : ℝ) + (lam2 : ℝ) → k ≤ n →
      condProb35 lam1 lam2 n k = condPMF35 lam1 lam2 n k

/-- 解答题 3-5 两个小问的合取。 -/
abbrev p3_5_stmt : Prop :=
  p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.midterm.y2025_spring.p3_5
