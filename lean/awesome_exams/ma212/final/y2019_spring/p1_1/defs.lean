module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_1

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-1 的给定对象

原题面：设随机变量 $X\sim N(\mu_1,\sigma_1^2)$，
$Y\sim N(\mu_2,\sigma_2^2)$，且有
$$P(|X-\mu_1|<1)>P(|Y-\mu_2|<1),$$
则下列选项中正确的是（见 `statement.lean`）。

建模约定：
- `σ : ℝ≥0` 表示标准差，`gaussianMeasure μ σ` 是均值 `μ`、方差 `σ^2`
  的正态分布测度 `ProbabilityTheory.gaussianReal μ (σ ^ 2)`；
- `probWithinOne μ σ` 精确表示 $P(|X-\mu|<1)$，即把集合
  $\{x\in\mathbb R: |x-\mu|<1\}$ 测度用 `Measure.real` 转为实数；
- 当 `σ = 0` 时 `gaussianReal μ 0` 为退化分布 `Measure.dirac μ`，
  此时该概率为 $1$；这不影响结论。
-/

/-- 均值 `μ`、标准差 `σ` 的正态分布测度（方差为 `σ^2`）。 -/
noncomputable def gaussianMeasure (μ : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  ProbabilityTheory.gaussianReal μ (σ ^ 2)

/-- 若 $X\sim N(\mu,\sigma^2)$，则 `probWithinOne μ σ` 为
$P(|X-\mu|<1)$ 的实数值。 -/
noncomputable def probWithinOne (μ : ℝ) (σ : ℝ≥0) : ℝ :=
  (gaussianMeasure μ σ).real {x : ℝ | |x - μ| < 1}

end

end awesome_exams.ma212.final.y2019_spring.p1_1
