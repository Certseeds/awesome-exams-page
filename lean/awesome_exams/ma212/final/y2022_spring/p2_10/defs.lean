module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_10

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-10 的给定对象

题面：考虑两个总体 $N(\mu_1,\sigma_1^2)$、$N(\mu_2,\sigma_2^2)$ 的假设问题
$H_0:\sigma_1^2\le\sigma_2^2$，$H_1:\sigma_1^2>\sigma_2^2$。
在各总体中分别抽取容量为 $m=21$、$n=27$ 的样本，$S_1^2,S_2^2$ 分别为样本方差，
且两组样本相互独立。则当 $\sigma_1^2=\sigma_2^2$ 时，统计量
$\frac{S_1^2}{S_2^2}\sim$ $\underline{\quad\quad\quad}$（请写出分布类型及参数）。

这里严格定义样本均值、无偏样本方差（分母为容量减一），并把两组样本合并为
`Fin 21 ⊕ Fin 27` 上的独立样本族。$F$ 分布按显式密度定义。
-/

/-- 容量为 `n` 的样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i : Fin n, X i ω) / (n : ℝ)

/-- 容量为 `n` 的无偏样本方差
$S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVar {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω =>
    (∑ i : Fin n, (X i ω - sampleMean n X ω) ^ 2) / ((n : ℝ) - 1)

/-- 把来自第一总体容量 $21$ 的样本 `X` 与来自第二总体容量 $27$ 的样本 `Y`
合并为指标类型 `Fin 21 ⊕ Fin 27` 上的一族随机变量。 -/
def allSample10 {Ω : Type*} (X : Fin 21 → Ω → ℝ) (Y : Fin 27 → Ω → ℝ) :
    (Fin 21 ⊕ Fin 27) → Ω → ℝ :=
  Sum.elim X Y

/-- 自由度 $(d_1,d_2)$ 的 $F$ 分布的密度函数。 -/
noncomputable def fPDF (d1 d2 x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma ((d1 + d2) / 2) /
        (Real.Gamma (d1 / 2) * Real.Gamma (d2 / 2)) *
      Real.rpow (d1 / d2) (d1 / 2) *
      Real.rpow x (d1 / 2 - 1) *
      Real.rpow (1 + (d1 / d2) * x) (-(d1 + d2) / 2)
  else 0

/-- 自由度 $(d_1,d_2)$ 的 $F$ 分布测度（由显式密度定义）。 -/
noncomputable def fMeasure (d1 d2 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fPDF d1 d2 x))

end

end awesome_exams.ma212.final.y2022_spring.p2_10
