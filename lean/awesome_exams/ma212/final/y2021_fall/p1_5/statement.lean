module

public import awesome_exams.ma212.final.y2021_fall.p1_5.defs
import Mathlib.Tactic.TypeStar
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-5

原题面：$X_1,X_2,\cdots,X_n$ 来自正态总体 $N(0,\sigma^2)$ 的样本，现检验假设
$H_0:\sigma^2=1$；$H_1:\sigma^2\neq 1$，则选用统计量（ ）。
(A) $\frac{\bar x}{s}\sqrt n$；
(B) $(n-1)S^2$；
(C) $\sum_{i=1}^n X_i^2$；
(D) $\sqrt n\bar X$。

命题 `p1_5_stmt` 在 $N(0,\sigma^2)$ 样本模型（$n\ge 2$，$\sigma>0$）下完整刻画
四个选项的数学性质，严格论证为何应选 (C)：
1. (C) 的枢轴分布与估计性质：$\frac1{\sigma^2}\sum_{i=1}^n X_i^2\sim\chi^2(n)$
   （在 $H_0:\sigma^2=1$ 下即 $\sum_{i=1}^n X_i^2\sim\chi^2(n)$）；
   $\hat\sigma_C^2=\frac1n\sum_{i=1}^n X_i^2$ 无偏且方差为 $2\sigma^4/n$。
2. 与 (B) 的对比：$\sum_{i=1}^n X_i^2=(n-1)S^2+n\bar X^2$，虽 $S^2$ 也无偏，
   但 $\operatorname{Var}(S^2)=2\sigma^4/(n-1)>\operatorname{Var}(\hat\sigma_C^2)$，
   因丢弃了已知均值 $\mu=0$ 对应的自由度 $n\bar X^2$。
3. 排除 (A)：对任意 $c>0$ 有 $\mathrm{statA}(cX)=\mathrm{statA}(X)$，具有正尺度不变性，
   其分布与 $\sigma$ 无关，不能检验 $\sigma^2=1$。
4. 排除 (D)：$\sqrt n\bar X\sim N(0,\sigma^2)$，期望恒为 $0$ 且关于 $0$ 对称。
-/

/-- 1-5 题（标准答案 (C)）：在 $N(0,\sigma^2)$ 样本模型（$n\ge 2$，$\sigma>0$）下，
完整证明 (C) 的 $\chi^2(n)$ 分布与更小方差无偏估计性质，并与 (B)、(A)、(D) 严格区分。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (σ : ℝ), 0 < σ →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ),
    iIndepFun X P →
    (∀ i : Fin n, HasLaw (X i) (gaussianReal 0 (normalVariance σ)) P) →
    HasLaw (fun ω => statC X ω / σ ^ 2) (chiSquareMeasure n) P ∧
    (σ ^ 2 = 1 → HasLaw (statC X) (chiSquareMeasure n) P) ∧
    (∫ ω, estC X ω ∂P) = σ ^ 2 ∧
    variance (estC X) P = 2 * σ ^ 4 / (n : ℝ) ∧
    (∀ ω : Ω, statC X ω = statB X ω + (n : ℝ) * (sampleMean X ω) ^ 2) ∧
    (∫ ω, sampleVariance X ω ∂P) = σ ^ 2 ∧
    variance (sampleVariance X) P = 2 * σ ^ 4 / ((n : ℝ) - 1) ∧
    variance (estC X) P < variance (sampleVariance X) P ∧
    (∀ (c : ℝ), 0 < c → ∀ ω : Ω, statA (scaleSample c X) ω = statA X ω) ∧
    HasLaw (statD X) (gaussianReal 0 (normalVariance σ)) P ∧
    (∫ ω, statD X ω ∂P) = 0 ∧
    HasLaw (fun ω => -statD X ω) (gaussianReal 0 (normalVariance σ)) P

end

end awesome_exams.ma212.final.y2021_fall.p1_5
