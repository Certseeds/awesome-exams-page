module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-2 的给定概念

原题面：已知随机变量 $X\sim N(2,\sigma^2)$，且有 $P(2<X<4)=0.3$，
则 $P(X<0)=\underline{\quad\quad\quad}$。

独立计算：正态分布关于均值 $\mu=2$ 对称，故 $P(0<X<2)=P(2<X<4)=0.3$，
又 $P(X<2)=0.5$（连续分布端点无质量），所以
$P(X<0)=P(X<2)-P(0<X<2)=0.5-0.3=0.2=\frac15$。

形式化约定：$N(\mu,\sigma^2)$ 用 `ProbabilityTheory.gaussianReal μ` 与
方差参数 $\sigma^2\ge0$ 严格定义；概率用 `Measure.real` 表示。
-/

/-- 均值为 `μ`、方差为 `σ^2` 的正态分布测度。 -/
noncomputable def normalWithVariance (μ σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩

end

end awesome_exams.ma212.final.y2022_fall.p2_2
