module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-10 的给定对象

题面：设 $X_1,\dots,X_n$ 来自总体 $X$ 的一个样本，$E(X)=\mu$，
$D(X)=\sigma^2$，记 $\bar X=\frac1n\sum X_i$、
$S^2=\frac1{n-1}\sum(X_i-\bar X)^2$，问 $c$ 为何值时
$(\bar X)^2-cS^2$ 是 $\mu^2$ 的无偏估计量。

`sampleMean210`、`sampleVar210` 分别定义样本均值与样本方差；
统计量为 `sampleMean210 x ^ 2 - c * sampleVar210 x`。
-/

/-- 样本均值 $\bar x$。 -/
noncomputable def sampleMean210 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- 样本方差 $s^2=\frac1{n-1}\sum_i(x_i-\bar x)^2$。 -/
noncomputable def sampleVar210 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - sampleMean210 x) ^ 2

end

end awesome_exams.ma212.final.y2023_spring.p2_10
