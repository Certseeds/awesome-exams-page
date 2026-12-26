module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_3

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-3 的给定对象

原题面：母鸡产蛋数 $X$ 服从参数为 $\lambda$ 的泊松分布，
每个蛋以概率 $p$ 孵化为小鸡。求母鸡孵出 $k$ 只小鸡的概率 $P(Y=k)$，
并说明 $Y$ 服从参数为 $\lambda p$ 的泊松分布。

独立核算与答案：$Y\mid X=n\sim\mathrm{Bin}(n,p)$，由全概率公式对任意
$k\in\mathbb N$，
$$P(Y=k)=\sum_{n=k}^{\infty}e^{-\lambda}\frac{\lambda^n}{n!}
\binom nk p^k(1-p)^{n-k}
=e^{-\lambda p}\frac{(\lambda p)^k}{k!},$$
这正是参数为 $\lambda p$ 的泊松分布。故 $Y\sim\mathrm{Poisson}(\lambda p)$。

建模约定：`thinnedMeasure33 lam p` 为按泊松权重混合二项条件分布的
稀疏化测度
$$\sum_{n\in\mathbb N}P(X=n)\cdot\mathrm{Bin}(n,p),$$
并断言其等于 `poissonMeasure (lam * pNN33 p)`。
`pNN33 p` 把 $p\in[0,1]$ 视为非负实数参数。
-/

/-- 把 $p\in[0,1]$ 视为 $\mathbb R_{\ge0}$ 中的参数。 -/
def pNN33 (p : I) : ℝ≥0 :=
  ⟨(p : ℝ), p.2.1⟩

/-- 稀疏化测度：以 $\mathrm{Poisson}(\lambda)$ 的权重混合 $\mathrm{Bin}(n,p)$。 -/
noncomputable def thinnedMeasure33 (lam : ℝ≥0) (p : I) : Measure ℕ :=
  Measure.sum (fun n : ℕ => (poissonMeasure lam {n}) • ProbabilityTheory.binomial n p)

/-- 稀疏化后的泊松参数 $(\lambda p)$（作为实数）。 -/
noncomputable def rate33 (lam : ℝ≥0) (p : I) : ℝ :=
  (lam : ℝ) * (p : ℝ)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_3
