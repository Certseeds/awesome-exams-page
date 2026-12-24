module

public import awesome_exams.ma212.final.y2023_spring.p2_10.defs
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-10

原题面：设 $X_1,X_2,\cdots,X_n$ 来自总体 $X$ 的一个样本，且有 $E(X)=\mu$
及 $D(X)=\sigma^2$。记 $\bar X=\frac1n\sum_{i=1}^n X_i$，
$S^2=\frac1{n-1}\sum_{i=1}^n(X_i-\bar X)^2$，则
$c=\underline{\quad\quad\quad}$ 时，$(\bar X)^2-cS^2$ 是未知参数 $\mu^2$
的无偏估计量。

独立计算：由于 $X_i$ 同分布且两两不相关，
$E(\bar X)=\mu$，$\operatorname{Var}(\bar X)=\sigma^2/n$，从而
$$E(\bar X^2)=\operatorname{Var}(\bar X)+(E\bar X)^2=\frac{\sigma^2}{n}+\mu^2.$$
又样本方差无偏，$E(S^2)=\sigma^2$。于是
$$E(\bar X^2-cS^2)=\frac{\sigma^2}{n}+\mu^2-c\sigma^2.$$
令其等于 $\mu^2$（$\sigma^2>0$）得 $c=\frac1n$。
答案：$\frac1n$。
-/

/-- 2-10 题：在给定样本均值与方差下，$\bar X^2-cS^2$ 是 $\mu^2$ 的无偏估计
当且仅当 $c=1/n$。 -/
abbrev p2_10_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ σ c : ℝ) (_hσ : 0 < σ) (X : Fin n → Ω → ℝ),
      (∀ i : Fin n, MemLp (X i) 2 P) →
      (∀ i : Fin n, ∫ ω : Ω, X i ω ∂P = μ) →
      (∀ i : Fin n, variance (X i) P = σ ^ 2) →
      iIndepFun X P →
      (∫ ω : Ω,
          ((sampleMean210 (fun i : Fin n => X i ω)) ^ 2 -
            c * sampleVar210 (fun i : Fin n => X i ω)) ∂P = μ ^ 2 ↔
        c = (n : ℝ)⁻¹)

end

end awesome_exams.ma212.final.y2023_spring.p2_10
