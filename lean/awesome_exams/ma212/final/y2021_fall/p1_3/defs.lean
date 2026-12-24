module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-3 的给定对象

原题面：设 $X_1,X_2,\cdots$ 为独立随机变量序列，且 $X_i$ 服从参数为 $\lambda$
的泊松分布，$i=1,2,\cdots$，则（ ）
(A) $\lim_{n\to\infty}P\{\frac{\sum_{i=1}^n X_i-n\lambda}{n\lambda}\le x\}=\Phi(x)$；
(B) 当 $n$ 充分大时，$\sum_{i=1}^n X_i$ 近似服从标准正态分布；
(C) 当 $n$ 充分大时，$\sum_{i=1}^n X_i$ 近似服从 $N(n\lambda,n\lambda)$；
(D) 当 $n$ 充分大时，$P(\sum_{i=1}^n X_i\le x)\approx\Phi(x)$。

独立核算：泊松分布 $\mathrm{Po}(\lambda)$ 的期望与方差均为 $\lambda$。
由独立同分布中心极限定理，
$$\frac{\sum_{i=1}^n X_i-n\lambda}{\sqrt{n\lambda}}
\ \xrightarrow{d}\ N(0,1),$$
即当 $n$ 充分大时 $\sum_{i=1}^n X_i$ 近似服从 $N(n\lambda,n\lambda)$，
故正确选项为 (C)。选项 (A) 的分母应为 $\sqrt{n\lambda}$（而非 $n\lambda$）；
(B) 方差不是 $1$；(D) 未作标准化。
-/

/-- 参数为实数 $\lambda$ 的泊松分布（作为 $\mathbb R$ 上的测度，即把
$\mathbb N$ 上的泊松测度经自然嵌入映入 $\mathbb R$）。 -/
noncomputable def poissonReal (lam : ℝ) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure (Real.toNNReal lam)).map (Nat.cast : ℕ → ℝ)

end

end awesome_exams.ma212.final.y2021_fall.p1_3
