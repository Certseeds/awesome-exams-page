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
在测试中，甲地将同一信号发送 34 次，乙地收到的信号样本均值为
表格中的数据：
|6|7|9|10|
接收方有某种理由猜测甲地发送的信号值为 10，问这种猜测是否正确？
($\alpha=0.05$)

独立核算：
(1) 方差 $\sigma^2$ 未知，用无偏样本方差 $S^2=64$ 估计，故 $S=8$，$n=9$。
按 $t$ 置信区间公式，给定精确 $t(8)$ 的 $0.975$ 上侧分位数 $q$
（即 `cdf (tMeasure 8) q = 39/40`，且由对称性
`cdf (tMeasure 8) (-q) = 1/40`），置信区间为
$$
\bar x\pm q\frac{S}{\sqrt n}
=760\pm q\frac{\sqrt{64}}{\sqrt9}
=760\pm\frac{8q}{3}.
$$
精确分位数 $q\approx 2.306$（题给表值），故按表值算出的近似区间约为
$[760-2.306\cdot 8/3,\ 760+2.306\cdot 8/3]\approx[753.85,766.15]$
（仅为注释中的近似值；命题不断言精确分位数等于表值 $2.306$）。
在抽样模型 `NormalSampleModel9 μ v`（9 个 iid $N(\mu,v)$ 样本，
枢轴 $(\bar X-\mu)/(S/\sqrt9)$ 精确服从 $t(8)$）下，
该对称 $t$ 区间覆盖真值 $\mu$ 的概率为 $1-\alpha=19/20$。

(2) 题面文字“发送 34 次”与数据表 `|6|7|9|10|`（4 个观测）不一致；
按最合理的标准解释取样本容量 $n=4$、数据向量 `data36 = (6,7,9,10)`。
（此为原题面排版/录入异常，详见 `defs.lean` 说明。）
由定义计算样本均值
$$
\bar x=\frac{6+7+9+10}{4}=8.
$$
（命题中 `sampleMeanN 4 data36 = 8` 是由向量求和与除法推出的计算等式，
不是定义恒真。）
总体标准差已知为 $\sigma=2$（方差 $4$）。检验
$H_0:\mu=10$ 对 $H_1:\mu\neq10$，显著性水平 $\alpha=0.05$，
双侧检验统计量
$$
z=\frac{\bar x-10}{\sigma/\sqrt4}
=\frac{8-10}{2/\sqrt4}
=-2.
$$
双侧拒绝域由精确标准正态 $0.975$ 上侧分位数 $q$ 给出（即
`IsQuantile (gaussianReal 0 1) (1 - α/2) q`，$1-\alpha/2=39/40$）：
$|z|>q$ 时拒绝 $H_0$。
题给表值 $U_{0.975}=1.96=49/25$ 作为显式近似条件
$q\le 49/25$ 使用；由于 $49/25<2=|-2|$，故拒绝 $H_0:\mu=10$，
即在 $\alpha=0.05$ 下认为该猜测不正确。
（若按字面 $n=34$ 并取相同的均值 8，则
$z=(8-10)/(2/\sqrt{34})=-\sqrt{34}\approx-5.83$，同样拒绝 $H_0$，
结论一致。）

答案：(1) 精确 $t(8)$ 置信区间
$\left[760-\dfrac{8q}{3},\,760+\dfrac{8q}{3}\right]$
（$q$ 为精确 $t(8)$ 的 $0.975$ 分位数；用表值 $2.306$ 近似为
$[753.85,766.15]$），覆盖概率 $19/20$；
(2) $\bar x=8$、$z=-2$，拒绝 $H_0:\mu=10$，猜测不正确。
-/

/-- 3-6(1)：样本来自 $N(\mu,\sigma^2)$、容量 $9$、无偏方差口径下，
对称 $t(8)$ 区间以精确 $0.975$ 分位数 $q$ 给出，覆盖真值 $\mu$ 的概率为
$19/20$；对题给 $\bar x=760$、$S^2=64$，端点公式为
$760\pm 8q/3$（不将表值 $2.306$ 当作精确分位数）。 -/
abbrev p3_6_1_stmt : Prop :=
  ∀ (μ : ℝ) (v : ℝ≥0), NormalSampleModel9 μ v →
    ∀ q : ℝ, T8QuantileModel q →
      (normalSampleMeasure9 μ v).real
          {x : Fin 9 → ℝ |
            μ ∈ tInterval9 q (sampleMeanN 9 x) (sampleVarN 9 x)} = 19 / 20 ∧
        tInterval9 q 760 64 =
          Set.Icc (760 - 8 * q / 3 : ℝ) (760 + 8 * q / 3 : ℝ)

/-- 3-6(2)：样本 `data36=(6,7,9,10)` 的样本均值计算为 $8$，
$z$ 统计量计算为 $-2$；对精确标准正态 $0.975$ 分位数 $q$
（`IsQuantile (gaussianReal 0 1) (1 - α/2) q`）及显式近似条件
$q\le 49/25$（对应表值 $1.96$），有 $|z|=|-2|>q$，故按
$H_0:\mu=10$ 对 $H_1:\mu\ne10$ 的双侧检验拒绝 $H_0$。 -/
abbrev p3_6_2_stmt : Prop :=
  sampleMeanN 4 data36 = 8 ∧
    zStat36 10 = -2 ∧
    ∀ q : ℝ,
      TwoSidedZTest36 q →
        q ≤ 49 / 25 →
          rejectH0_36 q

/-- 第 3-6 题：两个小问的合取。 -/
abbrev p3_6_stmt : Prop :=
  p3_6_1_stmt ∧ p3_6_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_6
