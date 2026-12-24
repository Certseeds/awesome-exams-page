module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_6

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- 自由度为 $(d_1,d_2)$ 的 $F$ 分布的显式密度：
$$
f_{F(d_1,d_2)}(x)=\frac{\Gamma((d_1+d_2)/2)}
{\Gamma(d_1/2)\Gamma(d_2/2)}
\left(\frac{d_1}{d_2}\right)^{d_1/2}
x^{d_1/2-1}
\left(1+\frac{d_1}{d_2}x\right)^{-(d_1+d_2)/2}
\mathbf 1_{x>0}.
$$ -/
noncomputable def fDensity36 (d1 d2 : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.Gamma (((d1 : ℝ) + (d2 : ℝ)) / 2) /
      (Real.Gamma ((d1 : ℝ) / 2) * Real.Gamma ((d2 : ℝ) / 2)) *
      Real.rpow ((d1 : ℝ) / (d2 : ℝ)) ((d1 : ℝ) / 2) *
      Real.rpow x ((d1 : ℝ) / 2 - 1) *
      Real.rpow (1 + ((d1 : ℝ) / (d2 : ℝ)) * x)
        (-(((d1 : ℝ) + (d2 : ℝ)) / 2))
  else 0

/-- 自由度为 $(d_1,d_2)$ 的 $F$ 分布测度（显式密度对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def fMeasure36 (d1 d2 : ℕ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fDensity36 d1 d2 x))

/-- 精确下分位数的定义：`q` 为概率测度 `μ` 的下 `p` 分位数，当且仅当
`μ.real (Iic q) = p`，且 `q` 是所有满足 `μ.real (Iic y) ≥ p` 的点 `y` 中最小者。 -/
def IsQuantile (μ : Measure ℝ) (p q : ℝ) : Prop :=
  μ.real (Set.Iic q) = p ∧ ∀ y : ℝ, p ≤ μ.real (Set.Iic y) → q ≤ y

/-- `q` 是 $F(4,5)$ 的精确 $0.95$ 下分位数（即上侧 $\alpha=0.05$ 的临界点）。 -/
def IsF45Quantile95 (q : ℝ) : Prop :=
  IsQuantile (fMeasure36 4 5) (19 / 20) q

/-- 容量为 $n$、来自 $N(\mu,\sigma^2)$（方差以实数 `σ2>0` 给出）的
独立同分布正态样本的乘积测度。 -/
noncomputable def normalSample36 (n : ℕ) (μ σ2 : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal μ (Real.toNNReal σ2))

/-- 样本均值 $\bar X=\frac1n\sum_{i=1}^n X_i$。 -/
noncomputable def sampleMean36 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 样本方差 $S^2=\frac{1}{n-1}\sum_{i=1}^n(X_i-\bar X)^2$。 -/
noncomputable def sampleVariance36 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, (x i - sampleMean36 n x) ^ 2

/-- 两独立正态样本的联合分布：第一个样本容量 5（甲），第二个容量 6（乙），
总体均值分别为 $\mu_1,\mu_2$，方差分别为 $\sigma_1^2,\sigma_2^2$。 -/
noncomputable def twoSample36 (μ1 μ2 σ1sq σ2sq : ℝ) :
    Measure ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
  (normalSample36 5 μ1 σ1sq).prod (normalSample36 6 μ2 σ2sq)

/-- 两个标准化样本方差的比值
$\dfrac{S_1^2/\sigma_1^2}{S_2^2/\sigma_2^2}$。 -/
noncomputable def fPivotRatio36 (σ1sq σ2sq : ℝ)
    (p : (Fin 5 → ℝ) × (Fin 6 → ℝ)) : ℝ :=
  ((sampleVariance36 5 p.1) / σ1sq) / ((sampleVariance36 6 p.2) / σ2sq)

/-- 标准抽样分布前提：在两个独立正态总体下，两个标准化样本方差之比服从
自由度为 $(4,5)$ 的 $F$ 分布。该命题对任意均值与任意正的方差成立，
是真实可满足的标准抽样定理，而非对本题结论的假设。 -/
def FPivotHasLaw36 (μ1 μ2 σ1sq σ2sq : ℝ) : Prop :=
  (twoSample36 μ1 μ2 σ1sq σ2sq).map (fPivotRatio36 σ1sq σ2sq) = fMeasure36 4 5

/-- 甲车床样本（来自题面表格）：$15.0,14.5,15.2,15.5,14.8$。 -/
noncomputable def dataA36 : Fin 5 → ℝ :=
  ![15, 29 / 2, 76 / 5, 31 / 2, 74 / 5]

/-- 乙车床样本（来自题面表格）：$15.2,15.0,14.8,15.2,15.0,15.0$。 -/
noncomputable def dataB36 : Fin 6 → ℝ :=
  ![76 / 5, 15, 74 / 5, 76 / 5, 15, 15]

/-- 由样本观测值计算的两个样本方差之比 $F=S_1^2/S_2^2$。 -/
noncomputable def sampleVarianceRatio36 (p : (Fin 5 → ℝ) × (Fin 6 → ℝ)) : ℝ :=
  sampleVariance36 5 p.1 / sampleVariance36 6 p.2

/-- 由题面原始数据算出的观测统计量 $F=S_1^2/S_2^2$。 -/
noncomputable def fStatObserved36 : ℝ :=
  sampleVariance36 5 dataA36 / sampleVariance36 6 dataB36

/-- 原假设 $H_0:\sigma_1^2\le\sigma_2^2$（乙车床加工精度不比甲高）。 -/
def H0VarianceRatio36 (σ1sq σ2sq : ℝ) : Prop :=
  σ1sq ≤ σ2sq

/-- 备择假设 $H_1:\sigma_2^2<\sigma_1^2$（乙车床加工精度比甲高，即乙方差更小）。 -/
def H1PrecisionHigherB36 (σ1sq σ2sq : ℝ) : Prop :=
  σ2sq < σ1sq

/-- 单侧 $F$ 检验的拒绝规则：若精确临界分位数小于检验统计量，则拒绝 $H_0$。 -/
def rejectPrecisionNull36 (q_F F : ℝ) : Prop :=
  q_F < F

end

end awesome_exams.ma212.final.y2020_spring.p3_6
