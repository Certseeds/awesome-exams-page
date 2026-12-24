module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-5 的给定对象

原题面：从正态总体 $N(3.4,6^2)$ 中抽取容量为 $n$ 的样本。如果要求其
样本均值位于区间 $(1.4,5.4)$ 内的概率不小于 $0.95$，问样本容量 $n$
至少应取多大？（注：标准正态分布函数值 $\Phi(1.96)=0.975$，
$\Phi(1.645)=0.95$）

建模约定：
- `normalSampleLaw35 n` 是从总体 $N(17/5,36)=N(3.4,6^2)$ 抽取的
  容量 `n` 独立样本 $X_1,\dots,X_n$ 的联合分布，用乘积测度
  `Measure.pi` 取 $n$ 个 `gaussianReal (17/5) (36 : ℝ≥0)` 严格定义
  （总体方差 $6^2=36$ 对应 `v : ℝ≥0`）；
- `sampleMean35 n ω = (1/n)∑_{i} ω i` 是样本均值；
- `meanLaw35 n = Measure.map (sampleMean35 n) (normalSampleLaw35 n)`
  是样本均值的推前分布，由联合分布严格构造（其应等于
  $N(17/5,\ 36/n)$ 是待证抽样分布结论，不写入定义）；
- `probMeanInInterval n` 是样本均值落入 $(1.4,5.4)=(7/5,27/5)$
  的概率（在推前分布 `meanLaw35 n` 下）；
- `Phi x = (gaussianReal 0 1).real (Set.Iic x)` 是标准正态分布函数
  $\Phi(x)=P(Z\le x)$ 的严格定义；
- `IsStdNormalQuantile p q` 定义精确的 $p$ 分位数：$0<p<1$ 且
  $\Phi(q)=p$。
- 题给表值 $\Phi(1.96)=0.975$ 是近似值；精确的 $0.975$ 分位数 $q$
  满足 $\Phi(q)=39/40$ 且 $q\in(39/20,49/25)=(1.95,1.96)$
  （实际 $q\approx1.95996$）。命题将 $q$ 的精确分位数方程与来自
  查表精度的区间界作为前提条件，不使用假的严格等式。
-/

/-- 标准正态分布函数 $\Phi(x)=P(Z\le x)$。 -/
noncomputable def Phi (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic x)

/-- 精确的标准正态 $p$ 分位数：$0<p<1$ 且 $\Phi(q)=p$。 -/
def IsStdNormalQuantile (p q : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ Phi q = p

/-- 来自总体 $N(3.4,6^2)$（均值 $17/5$、方差 $36$）的容量 `n`
独立样本向量的联合分布（乘积测度）。 -/
noncomputable def normalSampleLaw35 (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal (17 / 5) (36 : ℝ≥0))

/-- 样本均值 $\bar X_n=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean35 (n : ℕ) (ω : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ω i

/-- 样本均值的推前分布（由联合分布严格构造）。 -/
noncomputable def meanLaw35 (n : ℕ) : Measure ℝ :=
  Measure.map (sampleMean35 n) (normalSampleLaw35 n)

/-- 样本均值落入 $(1.4,5.4)=(7/5,27/5)$ 内的概率。 -/
noncomputable def probMeanInInterval (n : ℕ) : ℝ :=
  (meanLaw35 n).real (Set.Ioo (7 / 5) (27 / 5))

end

end awesome_exams.ma212.final.y2019_spring.p3_5
