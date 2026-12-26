module

public import Mathlib.Probability.Distributions.Binomial

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_9

open MeasureTheory ProbabilityTheory
open scoped unitInterval

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-9 的给定对象

题面：设 $X\sim b(n,p)$、$Y\sim b(m,p)$ 且相互独立，
则 $X+Y$ 的分布为 $\underline{\quad\quad\quad}$。

答案：$X+Y\sim b(n+m,p)$。独立二项变量之和仍为二项分布，
参数为 $n+m$ 与 $p$。形式化中，`sumBinomialLaw29 n m p` 为乘积分布
`binomial n p × binomial m p` 在加法映射 $(i,j)\mapsto i+j$ 下的推前。
-/

/-- 独立 $X\sim b(n,p)$、$Y\sim b(m,p)$ 时 $X+Y$ 的分布测度。 -/
noncomputable def sumBinomialLaw29 (n m : ℕ) (p : I) : Measure ℕ :=
  ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial m p)).map
    (fun q : ℕ × ℕ => q.1 + q.2)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_9
