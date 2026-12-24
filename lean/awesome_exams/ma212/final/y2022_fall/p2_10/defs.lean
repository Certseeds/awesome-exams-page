module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_10

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-10 的给定概念

原题面：设 $X_1,X_2,\cdots,X_n$ 是来自均匀分布总体
$X\sim U[\theta,3\theta+4]$ 的样本，则未知参数 $\theta$ 的矩估计量
$\hat\theta=\underline{\quad\quad\quad}$。

独立计算：总体均值
$$E_\theta[X]=\frac{\theta+(3\theta+4)}{2}=2\theta+2.$$
令样本一阶矩 $\bar X$ 等于总体一阶矩，得
$\bar X=2\hat\theta+2$，解出
$$\hat\theta=\frac{\bar X-2}{2}=\frac{\bar X}{2}-1.$$
（题面 $U[\theta,3\theta+4]$ 为通常区间记号，需 $\theta<3\theta+4$，即 $\theta>-2$。）

形式化约定：$\theta>-2$ 时，均匀分布用 `ProbabilityTheory.cond volume (Icc θ (3θ+4))`
严格定义；一阶矩由积分给出。命题断言总体均值等于 $2\theta+2$，
且对任意样本值，矩方程 $\bar X=E_\theta[X]$ 的唯一解为
$\theta=\bar X/2-1$。
-/

/-- 参数为 $\theta$ 的均匀分布 $U[\theta,3\theta+4]$（在 $\theta>-2$ 时为概率测度）。 -/
noncomputable def uniformFamily (θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond MeasureTheory.volume (Set.Icc θ (3 * θ + 4))

/-- 样本均值 $\bar X$。 -/
noncomputable def sampleMean (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i

end

end awesome_exams.ma212.final.y2022_fall.p2_10
