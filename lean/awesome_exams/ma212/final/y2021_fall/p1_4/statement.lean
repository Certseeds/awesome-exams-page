module

public import awesome_exams.ma212.final.y2021_fall.p1_4.defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-4

原题面：$X_1,X_2,\cdots,X_n$ 是正态分布 $N(0,\sigma^2)$ 的一个样本，若统计量
$k\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2$ 为 $\sigma^2$ 的无偏估计，则 $k$ 的值应该为（ ）。
(A) $\frac{1}{2n}$；
(B) $\frac{1}{2n-1}$；
(C) $\frac{1}{2n-2}$；
(D) $\frac{1}{n-1}$。

独立核算与答案：$X_i$ 独立同分布于 $N(0,\sigma^2)$，故
$E[(X_{i+1}-X_i)^2]=\mathrm{Var}(X_{i+1}-X_i)=2\sigma^2$，
于是 $\displaystyle E\Big[\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2\Big]=2(n-1)\sigma^2$。
要使其无偏，$k$ 必须且只需满足 $k\cdot 2(n-1)\sigma^2=\sigma^2$，即
$k=\frac{1}{2n-2}$，正确选项为 (C)。

命题 `p1_4_stmt` 断言：对任意 $\sigma>0$、$n\ge 2$ 及独立同分布
$N(0,\sigma^2)$ 样本，差分平方和的期望为 $2(n-1)\sigma^2$，且使其成为
$\sigma^2$ 无偏估计的系数 $k$ 唯一，等于 $(2n-2)^{-1}$。
-/

/-- 1-4 题（选项 (C)）：差分平方和期望为 $2(n-1)\sigma^2$，无偏系数为
$1/(2n-2)$。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (σ : ℝ), 0 < σ → ∀ (n : ℕ), 2 ≤ n →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ),
    iIndepFun X P →
    (∀ i : ℕ, HasLaw (X i) (gaussianReal 0 (normalVariance σ)) P) →
    (∫ ω, diffSum n X ω ∂P = (2 * (n : ℝ) - 2) * σ ^ 2) ∧
    (∀ k : ℝ, (∫ ω, k * diffSum n X ω ∂P = σ ^ 2) →
      k = (2 * (n : ℝ) - 2)⁻¹)

end

end awesome_exams.ma212.final.y2021_fall.p1_4
