module

public import awesome_exams.ma212.final.y2022_spring.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-6 题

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

独立核算：
(1) 方差 $\sigma^2$ 未知，用无偏样本方差 $S^2=64$ 估计，故 $S=8$，$n=9$。
$t(8)$ 分布测度 `tMeasure 8` 的概率归一化与精确闭式 CDF 可直接证明：
$$
F_{t(8)}(x)=\frac12+\frac{35}{32}\left(u-u^3+\frac35u^5-\frac17u^7\right),
\qquad u=\frac{x}{\sqrt{8+x^2}}.
$$
由此存在唯一精确 $0.975$ 分位数 $q$（满足 `cdf (tMeasure 8) q = 39/40`，且由奇对称性
`cdf (tMeasure 8) (-q) = 1/40`），并可无条件证出 $2.306 < q < 2.307$（附注表值为
$2.306$）。置信区间为
$$
\bar x\pm q\frac{S}{\sqrt n}
=760\pm q\frac{\sqrt{64}}{\sqrt9}
=760\pm\frac{8q}{3},
$$
其精确端点落在 $[753.84,753.86]$ 与 $[766.14,766.16]$ 内（按附注 $2.306$ 近似为
$[753.85,766.15]$）。在抽样模型 `NormalSampleModel9 μ v` 下，该随机区间覆盖真值
$\mu$ 的概率精确等于 $1-\alpha=19/20$。

(2) 样本容量 $n=4$，观测数据为 `data36 = (6,7,9,10)`，样本均值为
$$
\bar x=\frac{6+7+9+10}{4}=8.
$$
总体方差已知为 $\sigma^2=4$（$\sigma=2$）。检验 $H_0:\mu=10$ 对 $H_1:\mu\neq10$，
显著性水平 $\alpha=0.05$。对于 4 个独立同分布 $N(\mu,4)$ 随机样本 $X_1,\dots,X_4$，
在 $H_0:\mu=10$ 下由正态线性组合定理严格推得
$$
Z(X)=\frac{\bar X-10}{2/\sqrt4}=\bar X-10\sim N(0,1).
$$
观测检验统计量为 $z=(8-10)/(2/\sqrt4)=-2$。精确标准正态 $0.975$ 分位数 $q$ 存在，
满足 `gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39 / 40)`，双侧拒绝域
$\{|Z|>q\}$ 在 $H_0$ 下的第一类错误概率精确等于 $\alpha=1/20$。
又由高斯尾概率上界 $P(Z>2)\le\frac{4}{9\sqrt{2\pi}}e^{-2}<\frac1{40}$ 无条件证出
$q<2=|-2|$，从而严格拒绝 $H_0:\mu=10$，认为该猜测不正确。

答案：(1) 精确 $t(8)$ 置信区间
$\left[760-\dfrac{8q}{3},\,760+\dfrac{8q}{3}\right]$
（$q\in(2.306,2.307)$，端点分别落在 $[753.84,753.86]$ 与 $[766.14,766.16]$，
用表值 $2.306$ 近似为 $[753.85,766.15]$），覆盖概率 $19/20$；
(2) $\bar x=8$、$z=-2$，在 $H_0:\mu=10$ 下 $Z(X)\sim N(0,1)$ 且第一类错误概率为
$1/20$，无条件有 $q<2=|z|$，拒绝 $H_0:\mu=10$，猜测不正确。
-/

/-- 3-6(1)：严格证明 `tMeasure 8` 是概率测度且精确 $0.975$ 分位数 $q$ 存在；
在样本来自 $N(\mu,\sigma^2)$、容量 $9$、无偏方差口径与 `NormalSampleModel9` 下，
该对称 $t(8)$ 区间覆盖真值 $\mu$ 的概率精确等于 $19/20$；对观测值 $\bar x=760$、
$S^2=64$，区间为 $760\pm 8q/3$，且无条件有 $2.306 < q < 2.307$，
端点分别落在 $[753.84,753.86]$ 与 $[766.14,766.16]$ 内。 -/
abbrev p3_6_1_stmt : Prop :=
  IsProbabilityMeasure (tMeasure 8) ∧
    (∃ q : ℝ, T8QuantileModel q) ∧
    ∀ (μ : ℝ) (v : ℝ≥0), NormalSampleModel9 μ v →
      ∀ q : ℝ, T8QuantileModel q →
        (normalSampleMeasure9 μ v).real
            {x : Fin 9 → ℝ |
              μ ∈ tInterval9 q (sampleMeanN 9 x) (sampleVarN 9 x)} = 19 / 20 ∧
          tInterval9 q 760 64 =
            Set.Icc (760 - 8 * q / 3 : ℝ) (760 + 8 * q / 3 : ℝ) ∧
          ((2306 : ℝ) / 1000 < q ∧ q < (2307 : ℝ) / 1000) ∧
          ((75384 : ℝ) / 100 ≤ 760 - 8 * q / 3 ∧
            760 - 8 * q / 3 ≤ (75386 : ℝ) / 100) ∧
          ((76614 : ℝ) / 100 ≤ 760 + 8 * q / 3 ∧
            760 + 8 * q / 3 ≤ (76616 : ℝ) / 100)

/-- 3-6(2)：样本 `data36=(6,7,9,10)` 的样本均值为 $8$、观测 $z$ 统计量为 $-2$；
精确标准正态 $0.975$ 分位数 $q$（`gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39/40)`）
存在；对任意该精确分位数 $q$，无条件有 $q<2$ 从而按双侧检验拒绝 $H_0:\mu=10$，
且对任意 4 个独立同分布 $N(\mu,4)$ 随机样本，在 $H_0:\mu=10$ 下检验统计量
`zStatSample36 10 X` 严格服从 `gaussianReal 0 1`，双侧拒绝域 $\{|Z|>q\}$ 的精确
第一类错误概率等于显著性水平 `alpha36`（$1/20$）。 -/
abbrev p3_6_2_stmt : Prop :=
  sampleMeanN 4 data36 = 8 ∧
    zStat36 10 = -2 ∧
    (∃ q : ℝ,
      TwoSidedZTest36 q ∧
        gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39 / 40)) ∧
    ∀ q : ℝ,
      TwoSidedZTest36 q →
        gaussianReal 0 1 (Set.Iic q) = ENNReal.ofReal (39 / 40) ∧
          q < 2 ∧
          rejectH0_36 q ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : Fin 4 → Ω → ℝ) (μ : ℝ),
            IsNormalSample4 μ P X →
              μ ∈ H0_36 →
                HasLaw (zStatSample36 10 X) (gaussianReal 0 1) P ∧
                  P.real {ω : Ω | q < |zStatSample36 10 X ω|} = alpha36

/-- 第 3-6 题：两个小问的合取。 -/
abbrev p3_6_stmt : Prop :=
  p3_6_1_stmt ∧ p3_6_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_6
