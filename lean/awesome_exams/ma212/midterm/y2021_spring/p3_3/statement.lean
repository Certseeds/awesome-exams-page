module

public import awesome_exams.ma212.midterm.y2021_spring.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_3

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-3

原题面：母鸡产蛋数 $X$ 服从参数为 $\lambda$ 的泊松分布，
每个蛋以概率 $p$ 孵化为小鸡。求母鸡孵出 $k$ 只小鸡的概率 $P(Y=k)$，
并说明 $Y$ 服从参数为 $\lambda p$ 的泊松分布。

独立核算与答案：$Y\mid X=n\sim\mathrm{Bin}(n,p)$，
$$P(Y=k)=\sum_{n=k}^\infty e^{-\lambda}\frac{\lambda^n}{n!}
\binom nk p^k(1-p)^{n-k}
=e^{-\lambda p}\frac{(\lambda p)^k}{k!}.$$
故 $Y\sim\mathrm{Poisson}(\lambda p)$，且对任意 $k$ 上述单点概率成立。
-/

/-- 解答题 3-3：泊松稀疏化测度是概率测度，等于
$\mathrm{Poisson}(\lambda p)$，且单点概率为
$e^{-\lambda p}(\lambda p)^k/k!$。 -/
abbrev p3_3_stmt : Prop :=
  ∀ (lam : ℝ≥0) (p : I),
    IsProbabilityMeasure (thinnedMeasure33 lam p) ∧
    thinnedMeasure33 lam p = poissonMeasure (lam * pNN33 p) ∧
    ∀ k : ℕ, (thinnedMeasure33 lam p).real {k} =
      Real.exp (-(rate33 lam p)) * (rate33 lam p) ^ k /
        (k.factorial : ℝ)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_3
