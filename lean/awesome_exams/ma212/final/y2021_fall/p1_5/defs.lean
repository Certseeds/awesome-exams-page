module

public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic.TypeStar
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-5 的给定对象

原题面：$X_1,X_2,\cdots,X_n$ 来自正态总体 $N(0,\sigma^2)$ 的样本，现检验假设
$H_0:\sigma^2=1$；$H_1:\sigma^2\neq 1$，则选用统计量（ ）。
(A) $\frac{\bar x}{s}\sqrt n$；
(B) $(n-1)S^2$；
(C) $\sum_{i=1}^n X_i^2$；
(D) $\sqrt n\bar X$。

独立核算与各选项严格区分（$n\ge 2$，$\sigma>0$）：
- 选项 (C) $T_C=\sum_{i=1}^n X_i^2$：对任意 $\sigma>0$ 有
  $T_C/\sigma^2\sim\chi^2(n)=\Gamma(n/2,1/2)$，特别在 $H_0:\sigma^2=1$ 下
  $T_C\sim\chi^2(n)$；对应方差估计 $\hat\sigma_C^2=T_C/n$ 是 $\sigma^2$ 的无偏估计，
  方差为 $2\sigma^4/n$。
- 选项 (B) $T_B=(n-1)S^2$：满足平方和分解 $T_C=T_B+n\bar X^2$，虽有
  $E[S^2]=\sigma^2$，但因丢弃了已知均值 $\mu=0$ 提供的自由度 $n\bar X^2$，其方差
  $\operatorname{Var}(S^2)=2\sigma^4/(n-1)>2\sigma^4/n=\operatorname{Var}(T_C/n)$，
  有效性严格劣于 (C)。
- 选项 (A) $T_A=\frac{\bar X}{S}\sqrt n$：对任意正数 $c>0$ 满足正尺度不变性
  $T_A(cX)=T_A(X)$，分布与 $\sigma$ 完全无关，无法用于检验 $\sigma^2=1$。
- 选项 (D) $T_D=\sqrt n\bar X$：服从 $N(0,\sigma^2)$，期望恒为 $0$ 且关于 $0$ 对称，
  是均值检验统计量，不能直接按 $\chi^2(n)$ 检验方差。

故标准答案为 (C)。
-/

/-- 正态总体方差 $\sigma^2$ 对应的非负实数参数。 -/
noncomputable def normalVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- $\chi^2$ 分布 $\chi^2(k)$ 作为 $\Gamma(k/2,1/2)$ 分布（形状 $k/2$、速率 $1/2$）
的测度；Mathlib 以 `gammaMeasure` 显式定义其密度。 -/
noncomputable def chiSquareMeasure (k : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure ((k : ℝ) / 2) (1 / 2)

/-- 样本均值 $\bar X=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, X i ω) / (n : ℝ)

/-- 无偏样本方差 $S^2=\frac{1}{n-1}\sum_{i=1}^n (X_i-\bar X)^2$。 -/
noncomputable def sampleVariance {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, (X i ω - sampleMean X ω) ^ 2) / ((n : ℝ) - 1)

/-- 选项 (A) 统计量 $\frac{\bar X}{S}\sqrt n$。 -/
noncomputable def statA {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (sampleMean X ω / Real.sqrt (sampleVariance X ω)) * Real.sqrt (n : ℝ)

/-- 选项 (B) 统计量 $(n-1)S^2$。 -/
noncomputable def statB {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1) * sampleVariance X ω

/-- 选项 (C) 统计量 $\sum_{i=1}^n X_i^2$。 -/
noncomputable def statC {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X i ω) ^ 2

/-- 由选项 (C) 导出的方差无偏估计 $\frac1n\sum_{i=1}^n X_i^2$。 -/
noncomputable def estC {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  statC X ω / (n : ℝ)

/-- 选项 (D) 统计量 $\sqrt n\bar X$。 -/
noncomputable def statD {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (n : ℝ) * sampleMean X ω

/-- 将样本按正标量 $c$ 整体缩放得到的样本 $cX$。 -/
def scaleSample {n : ℕ} {Ω : Type*} (c : ℝ)
    (X : Fin n → Ω → ℝ) : Fin n → Ω → ℝ :=
  fun i ω => c * X i ω

end

end awesome_exams.ma212.final.y2021_fall.p1_5
