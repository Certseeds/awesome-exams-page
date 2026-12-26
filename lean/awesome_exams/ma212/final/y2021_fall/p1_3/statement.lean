module

public import awesome_exams.ma212.final.y2021_fall.p1_3.defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_3

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-3

原题面：设 $X_1,X_2,\cdots$ 为独立随机变量序列，且 $X_i$ 服从参数为 $\lambda$
的泊松分布，$i=1,2,\cdots$，则（ ）
(A) $\lim_{n\to\infty}P\{\frac{\sum_{i=1}^n X_i-n\lambda}{n\lambda}\le x\}=\Phi(x)$；
(B) 当 $n$ 充分大时，$\sum_{i=1}^n X_i$ 近似服从标准正态分布；
(C) 当 $n$ 充分大时，$\sum_{i=1}^n X_i$ 近似服从 $N(n\lambda,n\lambda)$；
(D) 当 $n$ 充分大时，$P(\sum_{i=1}^n X_i\le x)\approx\Phi(x)$。

独立核算与答案：$\mathrm{Po}(\lambda)$ 的期望、方差均为 $\lambda$。由中心极限定理，
标准化和 $(\sum_{i=1}^n X_i-n\lambda)/\sqrt{n\lambda}$ 依分布收敛到 $N(0,1)$，
即 $\sum_{i=1}^n X_i$ 近似服从 $N(n\lambda,n\lambda)$，正确选项为 (C)。
选项 (A)、(D) 的标准化错误，(B) 将极限分布的方差误认为 $1$。

命题 `p1_3_stmt` 断言：对任意 $\lambda>0$、任意独立同分布的
$\mathrm{Po}(\lambda)$ 实值随机变量序列 $X_i$ 及任意标准正态变量 $Y$，
上述标准化和在 $n\to\infty$ 时依分布收敛到 $Y$。
-/

/-- 1-3 题（选项 (C) 并排除错项 (A)、(B)、(D)）：对任意 $\lambda>0$，独立同分布的
$\mathrm{Po}(\lambda)$ 随机变量之和的标准化版本依分布收敛到标准正态分布；
而 (A) 分母误为 $n\lambda$ 时左尾 $x=-1$ 的概率趋于 $0\neq\Phi(-1)$，
(B)/(D) 未标准化和满足 $P(\sum_{k<n} X_k \le 0)\to 0\neq\Phi(0)$。 -/
abbrev p1_3_stmt.{u, v} : Prop :=
  ∀ (lam : ℝ), 0 < lam →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ),
    iIndepFun X P →
    (∀ i : ℕ, HasLaw (X i) (poissonReal lam) P) →
    HasLaw Y (gaussianReal 0 1) P' →
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) =>
        (Real.sqrt ((n : ℝ) * lam))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam))
      atTop Y (fun _ : ℕ => P) P' ∧
    ¬ Tendsto
      (fun n : ℕ => P.real {ω : Ω |
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * lam) / ((n : ℝ) * lam) ≤ -1})
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) (-1))) ∧
    ¬ Tendsto
      (fun n : ℕ => P.real {ω : Ω | ∑ k ∈ Finset.range n, X k ω ≤ 0})
      atTop (𝓝 (ProbabilityTheory.cdf (gaussianReal 0 1) 0))

end

end awesome_exams.ma212.final.y2021_fall.p1_3
