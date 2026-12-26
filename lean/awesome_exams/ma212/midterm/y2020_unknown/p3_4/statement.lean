module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_4

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-4

原题面：设随机变量 $X,Y$ 服从泊松分布 $X\sim P(\lambda_1)$、
$Y\sim P(\lambda_2)$，且 $X$ 与 $Y$ 相互独立。
(1) 求 $X$ 与 $Y$ 的联合分布律；(2) 求条件概率
$P(X=k\mid X+Y=n)$，其中 $n\ge k$ 为非负整数。

答案：(1) 联合分布律
$$P(X=k,Y=j)=e^{-(\lambda_1+\lambda_2)}
\frac{\lambda_1^k\lambda_2^j}{k!\,j!};$$
(2) 当 $\lambda_1+\lambda_2>0$ 时，
$$P(X=k\mid X+Y=n)
=\binom nk\left(\frac{\lambda_1}{\lambda_1+\lambda_2}\right)^k
\left(\frac{\lambda_2}{\lambda_1+\lambda_2}\right)^{n-k},\qquad k\le n.$$
-/

/-- 解答题 3-4(1)：联合分布律为两个泊松质量函数之积。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ (lam1 lam2 : ℝ≥0) (k j : ℕ),
    (poissonPair34 lam1 lam2).real {p : ℕ × ℕ | p.1 = k ∧ p.2 = j} =
      jointPMF34 lam1 lam2 k j

/-- 解答题 3-4(2)：在 $\lambda_1+\lambda_2>0$ 且 $k\le n$ 下，
条件概率为二项型公式。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ (lam1 lam2 : ℝ≥0) (n k : ℕ),
    0 < (lam1 : ℝ) + (lam2 : ℝ) → k ≤ n →
      condProb34 lam1 lam2 n k = condPMF34 lam1 lam2 n k

/-- 解答题 3-4 两个小问的合取。 -/
abbrev p3_4_stmt : Prop := p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_4
