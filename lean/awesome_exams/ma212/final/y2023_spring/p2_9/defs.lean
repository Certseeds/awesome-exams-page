module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_9

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-9 的给定对象

题面：设 $X_1,\dots,X_n$ 为正态总体 $N(\mu,\sigma^2)$ 的一个样本，求
$n(\bar X-\mu)^2+(n-1)S^2$ 的方差，其中
$\bar X=\frac1n\sum X_i$、$S^2=\frac1{n-1}\sum(X_i-\bar X)^2$。

`sampleMean29`、`sampleVar29` 分别定义样本均值与样本方差，
`stat29 μ x` 为统计量 $n(\bar x-\mu)^2+(n-1)s^2$。
-/

/-- 样本均值 $\bar x$。 -/
noncomputable def sampleMean29 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- 样本方差 $s^2=\frac1{n-1}\sum_i(x_i-\bar x)^2$。 -/
noncomputable def sampleVar29 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (x i - sampleMean29 x) ^ 2

/-- 统计量 $n(\bar x-\mu)^2+(n-1)s^2$。 -/
noncomputable def stat29 {n : ℕ} (μ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (sampleMean29 x - μ) ^ 2 +
    ((n : ℝ) - 1) * sampleVar29 x

end

end awesome_exams.ma212.final.y2023_spring.p2_9
