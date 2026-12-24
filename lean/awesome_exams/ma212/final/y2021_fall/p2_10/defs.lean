module

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-10 的给定对象

原题面：设 $X_1,X_2,\cdots,X_m$ 为来自二项分布总体 $b(n,p)$ 的样本，
$\bar X$ 和 $S^2$ 分别为样本均值和样本方差。记统计量
$T=\bar X-S^2$，则 $E(T)=$ ______。

独立核算：二项总体 $b(n,p)$ 满足 $E(X)=np$，$D(X)=np(1-p)$。
对独立同分布样本（$m\ge2$），
$E(\bar X)=np$，且无偏样本方差
$S^2=\frac{1}{m-1}\sum_{i=1}^m(X_i-\bar X)^2$ 满足
$E(S^2)=D(X)=np(1-p)$。于是
$$E(T)=E(\bar X)-E(S^2)=np-np(1-p)=np^2.$$
答案：$np^2$。
-/

/-- 二项分布 $b(n,p)$ 作为 $\mathbb R$ 上的测度（把 $\mathbb N$ 上的
二项测度经自然嵌入映入 $\mathbb R$）。 -/
noncomputable def binomReal (n : ℕ) (p : unitInterval) : Measure ℝ :=
  (ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)

/-- 容量为 $m$ 的样本均值 $\bar X=\frac1m\sum_i X_i$。 -/
noncomputable def sampleMean {Ω : Type*} {m : ℕ}
    (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin m, X i ω) / (m : ℝ)

/-- 容量为 $m$ 的无偏样本方差
$S^2=\frac{1}{m-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance {Ω : Type*} {m : ℕ}
    (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin m, (X i ω - sampleMean X ω) ^ 2) / ((m : ℝ) - 1)

end

end awesome_exams.ma212.final.y2021_fall.p2_10
