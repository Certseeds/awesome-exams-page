module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-6 题的形式化约定与给定数据

题面：求解以下两个问题：
(1) 设雷达速度测量值 $X\sim N(\mu,\sigma^2)$，且雷达没有系统误差。
今用雷达测得飞机的 9 个飞行数据（样本）的平均值为 760，方差为 64。
求飞机飞行速度的置信区间（$1-\alpha=95\%$）。
(2) 从甲地发送一个信号到乙地，由于存在线路噪声干扰，使得甲地发送一个幅值为
$\mu$ 的信号，而乙地收到的信号是一个服从 $N(\mu,4)$ 分布的随机变量。
在测试中，甲地将同一信号发送 4 次，乙地收到的信号样本值为
|6|7|9|10|
接收方有某种理由猜测甲地发送的信号值为 10，问这种猜测是否正确？
($\alpha=0.05$)

形式化口径：
- 精确分位数用 CDF 定义：`IsQuantile μ level x` 表示 `cdf μ x = level`；
  `IsSymmetricQuantile μ level x` 还同时要求下侧分位点 `-x` 满足
  `cdf μ (-x) = 1 - level`。`quantile μ level` 则以 `sSup` 给出分位数。
  试卷附注中的 $t_{0.975}(8)=2.306$ 与 $U_{0.975}=1.96$ 仅作数值参考，
  不作为精确分位数的定义值或前提假设；分位数存在性、对称性及数值界均在
  `solution.lean` 中无条件证明。
- Student $t$ 分布 Mathlib 无内建定义，这里按显式密度严格定义 `tMeasure df`：
  $$
  f_{t(df)}(x)=\frac{\Gamma((df+1)/2)}
  {\sqrt{df\pi}\,\Gamma(df/2)}
  \left(1+\frac{x^2}{df}\right)^{-(df+1)/2}.
  $$
  `IsProbabilityMeasure (tMeasure 8)` 不作为前提，而在 `solution.lean` 中
  通过闭式原函数严格证明归一化。
- 样本均值按 $\bar X=\frac1n\sum_{i=1}^nX_i$，样本方差按无偏口径
  $S^2=\frac{1}{n-1}\sum_{i=1}^n(X_i-\bar X)^2$ 定义（`sampleMeanN`、
  `sampleVarN`）。
- (1) 以乘积测度 `normalSampleMeasure9 μ v`（$\sigma^2=v$）表示 9 个独立同分布
  $N(\mu,v)$ 样本；`pivot9 μ` 为枢轴 $(\bar X-\mu)/(S/\sqrt9)$。
  `NormalSampleModel9 μ v` 为标准抽样分布前提：$v>0$、枢轴服从精确 $t(8)$
  分布 `tMeasure 8`、样本方差几乎处处为正。
- (2) 以 `IsNormalSample4 μ P X` 表示一般概率空间上 4 个独立同分布 $N(\mu,4)$
  随机变量（方差 $4$，即已知标准差 $\sigma=2$）；观测数据为
  `data36 = (6,7,9,10)`，样本均值 `sampleMean36 = sampleMeanN 4 data36`，
  检验假设为 $H_0:\mu=10$ 对 $H_1:\mu\neq10$，显著性水平 $\alpha=0.05$。
  在 $H_0:\mu=10$ 下，由独立正态线性组合定理直接证明随机检验统计量
  `zStatSample36 10 X` 精确服从 `gaussianReal 0 1`，精确临界分位数 $q$ 满足
  `gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39 / 40)`，双侧拒绝域
  $\{|Z|>q\}$ 的第一类错误概率精确等于 `alpha36`，且由高斯尾概率上界无条件证出
  $q<2=|-2|$，从而严格拒绝 $H_0$。
-/

/-- 分位数定义：`IsQuantile μ level x` 表示分布 `μ` 的 CDF 在 `x` 处取 `level`，
即 $F_\mu(x)=\mathrm{level}$。 -/
def IsQuantile (μ : Measure ℝ) (level x : ℝ) : Prop :=
  cdf μ x = level

/-- 对称双侧分位点：`x` 是 `level` 分位点且 `-x` 是 `1-level` 分位点。 -/
def IsSymmetricQuantile (μ : Measure ℝ) (level x : ℝ) : Prop :=
  IsQuantile μ level x ∧ IsQuantile μ (1 - level) (-x)

/-- 用 `sSup` 定义的 `level` 分位数（精确 CDF 分位点的等价上确界形式）。 -/
noncomputable def quantile (μ : Measure ℝ) (level : ℝ) : ℝ :=
  sSup {x : ℝ | cdf μ x ≤ level}

/-- 自由度为 `df` 的 Student $t$ 分布的密度函数（显式密度）。 -/
noncomputable def tPDFReal (df x : ℝ) : ℝ :=
  if 0 < df then
    (Real.Gamma ((df + 1) / 2) /
        (Real.sqrt (df * Real.pi) * Real.Gamma (df / 2))) *
      Real.rpow (1 + x ^ 2 / df) (-(df + 1) / 2)
  else 0

/-- 自由度为 `df` 的 Student $t$ 分布测度（对 Lebesgue 测度取 `withDensity`）。 -/
noncomputable def tMeasure (df : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (tPDFReal df x))

/-- 容量为 `n` 的样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMeanN (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- 容量为 `n` 的（无偏）样本方差
$S^2=\frac{1}{n-1}\sum_i(X_i-\bar X)^2$。 -/
noncomputable def sampleVarN (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - sampleMeanN n x) ^ 2) / ((n : ℝ) - 1)

/-- 来自 $N(\mu,v)$ 总体的容量 $9$ 的独立同分布样本的联合分布测度。 -/
noncomputable def normalSampleMeasure9 (μ : ℝ) (v : ℝ≥0) : Measure (Fin 9 → ℝ) :=
  Measure.pi (fun _ : Fin 9 => gaussianReal μ v)

/-- 容量 $9$ 的正态样本枢轴统计量
$T=\dfrac{\bar X-\mu}{S/\sqrt9}$。 -/
noncomputable def pivot9 (μ : ℝ) (x : Fin 9 → ℝ) : ℝ :=
  (sampleMeanN 9 x - μ) / (Real.sqrt (sampleVarN 9 x) / Real.sqrt 9)

/-- 容量 $9$ 的 $t$ 置信区间（给定置信分位点 `q`、样本均值与样本方差：
$\bar x\pm q\sqrt{S^2}/\sqrt9$）。 -/
noncomputable def tInterval9 (q xbar s2 : ℝ) : Set ℝ :=
  Set.Icc (xbar - q * Real.sqrt s2 / Real.sqrt 9)
    (xbar + q * Real.sqrt s2 / Real.sqrt 9)

/-- 第 3-6(1) 题的标准抽样模型谓词（可满足、非循环）：
$v=\sigma^2>0$，样本来自 $N(\mu,v)$ 的独立同分布容量 $9$ 样本，
枢轴 $(\bar X-\mu)/(S/\sqrt9)$ 精确服从 $t(8)$ 分布，
且样本方差几乎处处为正。 -/
def NormalSampleModel9 (μ : ℝ) (v : ℝ≥0) : Prop :=
  0 < (v : ℝ) ∧
    HasLaw (pivot9 μ) (tMeasure 8) (normalSampleMeasure9 μ v) ∧
    (∀ᵐ x ∂(normalSampleMeasure9 μ v), 0 < sampleVarN 9 x)

/-- 第 3-6(1) 题所用的精确分位数谓词：`q` 是精确的 $t(8)$ 的 $0.975$ 上侧分位数
（`cdf (tMeasure 8) q = 39 / 40`）。`tMeasure 8` 的概率测度归一化与对称性均在
`solution.lean` 中严格证明，不作为前提假设。 -/
def T8QuantileModel (q : ℝ) : Prop :=
  IsQuantile (tMeasure 8) (39 / 40) q

/-- 第 3-6(2) 题的随机样本模型：$X_1, X_2, X_3, X_4$ 相互独立且均服从
$N(\mu, 4)$。 -/
def IsNormalSample4 (μ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin 4 → Ω → ℝ) : Prop :=
  iIndepFun X P ∧ ∀ i : Fin 4, HasLaw (X i) (gaussianReal μ 4) P

/-- 第 3-6(2) 题容量 $4$ 随机样本的样本均值
$\bar X(\omega)=\frac14\sum_{i=1}^4 X_i(\omega)$。 -/
noncomputable def sampleMean4 {Ω : Type*} (X : Fin 4 → Ω → ℝ) (ω : Ω) : ℝ :=
  sampleMeanN 4 (fun i => X i ω)

/-- 第 3-6(2) 题的四个观测值 $(6,7,9,10)$。 -/
def data36 : Fin 4 → ℝ := ![6, 7, 9, 10]

/-- 第 3-6(2) 题的样本均值（由 `data36` 与容量 $4$ 计算）。 -/
noncomputable def sampleMean36 : ℝ := sampleMeanN 4 data36

/-- 第 3-6(2) 题已知的总体标准差 $\sigma=2$（因为 $N(\mu,4)$）。 -/
def sigma36 : ℝ := 2

/-- 第 3-6(2) 题检验 $H_0:\mu=\mu_0$ 的观测双侧 $z$ 统计量
$z=\dfrac{\bar x-\mu_0}{\sigma/\sqrt 4}$。 -/
noncomputable def zStat36 (μ0 : ℝ) : ℝ :=
  (sampleMean36 - μ0) / (sigma36 / Real.sqrt 4)

/-- 第 3-6(2) 题检验 $H_0:\mu=\mu_0$ 的随机双侧 $Z$ 统计量
$Z(X)=\dfrac{\bar X-\mu_0}{\sigma/\sqrt 4}$。 -/
noncomputable def zStatSample36 (μ0 : ℝ) {Ω : Type*}
    (X : Fin 4 → Ω → ℝ) (ω : Ω) : ℝ :=
  (sampleMean4 X ω - μ0) / (sigma36 / Real.sqrt 4)

/-- 第 3-6(2) 题的原假设 $H_0:\mu=10$（参数集合）。 -/
def H0_36 : Set ℝ := {μ : ℝ | μ = 10}

/-- 第 3-6(2) 题的备择假设 $H_1:\mu\neq 10$（参数集合）。 -/
def H1_36 : Set ℝ := {μ : ℝ | μ ≠ 10}

/-- 第 3-6(2) 题的显著性水平 $\alpha=0.05$。 -/
noncomputable def alpha36 : ℝ := 1 / 20

/-- 第 3-6(2) 题的双侧 $z$ 检验临界分位数定义：在显著性水平 `alpha36 = 0.05` 下，
精确临界分位点 `q` 为标准正态分布 `gaussianReal 0 1` 的 $1-\alpha/2=0.975$ 分位数。 -/
def TwoSidedZTest36 (q : ℝ) : Prop :=
  IsQuantile (gaussianReal 0 1) (1 - alpha36 / 2) q

/-- 双侧检验根据观测统计量 $z$ 与精确临界分位点 $q$ 的拒绝规则：
$|z|>q$ 时拒绝 $H_0$。 -/
def rejectH0_36 (q : ℝ) : Prop :=
  q < |zStat36 10|

end

end awesome_exams.ma212.final.y2022_spring.p3_6
