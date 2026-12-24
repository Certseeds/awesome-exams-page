module

public import awesome_exams.ma212.final.y2019_spring.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-5

原题面：从正态总体 $N(3.4,6^2)$ 中抽取容量为 $n$ 的样本。如果要求其
样本均值位于区间 $(1.4,5.4)$ 内的概率不小于 $0.95$，问样本容量 $n$
至少应取多大？（注：标准正态分布函数值 $\Phi(1.96)=0.975$，
$\Phi(1.645)=0.95$）

独立计算与答案：**样本容量至少取 $n=35$**。

设 $X_1,\dots,X_n$ 独立同分布于 $N(3.4,6^2)$，联合分布由
`normalSampleLaw35 n` 严格构造，样本均值 $\bar X_n$ 的分布是其推前
`meanLaw35 n`。由独立正态变量和的分布（特征函数或卷积），
$$\bar X_n\sim N\left(3.4,\frac{6^2}{n}\right)
  =N\left(\frac{17}{5},\frac{36}{n}\right),$$
标准化 $Z=(\bar X_n-3.4)/(6/\sqrt n)\sim N(0,1)$。区间
$(1.4,5.4)$ 关于 $3.4$ 对称、半宽为 $2$，于是
$$P(1.4<\bar X_n<5.4)
 =P\left(|Z|<\frac{2\sqrt n}{6}\right)
 =P\left(|Z|<\frac{\sqrt n}{3}\right)
 =2\Phi\left(\frac{\sqrt n}{3}\right)-1.$$
要求该概率不小于 $0.95$：
$$2\Phi\left(\frac{\sqrt n}{3}\right)-1\ge0.95
 \iff \Phi\left(\frac{\sqrt n}{3}\right)\ge0.975=\frac{39}{40}.$$
标准正态分布函数 $\Phi$ 严格递增。设 $q$ 为精确的 $0.975$ 分位数：
$$\Phi(q)=\frac{39}{40}.$$
查表值 $1.96$ 的可靠精度给出
$$\frac{39}{20}=1.95<q<\frac{49}{25}=1.96$$
（实际 $q\approx1.959964$；$\Phi(1.95)\approx0.97441<0.975$，
$\Phi(1.96)\approx0.97500>0.975$）。于是
$$\Phi\left(\frac{\sqrt n}{3}\right)\ge\Phi(q)
 \iff \frac{\sqrt n}{3}\ge q.$$
由上述界：
- $n\le34$ 时 $\sqrt n/3\le\sqrt{34}/3<1.95<q$，概率小于 $0.95$；
  （$\sqrt{34}/3<39/20$ 等价于 $34/9<(39/20)^2$，即
  $13600<13689$。）
- $n\ge35$ 时 $\sqrt n/3\ge\sqrt{35}/3>1.96>q$，概率大于 $0.95$；
  （$\sqrt{35}/3>49/25$ 等价于 $35/9>(49/25)^2$，即
  $21875>21609$。）
故最小整数样本容量为 $n=35$。
注：$\Phi(1.645)=0.95$ 对应单侧 $0.95$ 分位数，本题是双侧区间，
故使用 $0.975$ 分位数；该表值在证明中不必使用。

形式化命题 `p3_5_stmt`：对任意满足精确分位数方程
`IsStdNormalQuantile (39/40) q` 且位于查表误差区间
`39/20 < q < 49/25` 的实数 $q$，对任意 $n\ge1$：
1. 由独立正态样本的乘积测度推前定义的概率满足
   `probMeanInInterval n = 2 * Phi (√n / 3) - 1`；
2. `19/20 ≤ probMeanInInterval n ↔ 35 ≤ n`。
-/

/-- 第 3-5 题：精确标准正态 $0.975$ 分位数 $q$（由查表精度知
$q\in(1.95,1.96)$）下，样本均值落入 $(1.4,5.4)$ 的概率为
$2\Phi(\sqrt n/3)-1$，且该概率不小于 $0.95$ 当且仅当 $n\ge35$。 -/
abbrev p3_5_stmt : Prop :=
  ∀ (q : ℝ),
    IsStdNormalQuantile (39 / 40) q →
    39 / 20 < q →
    q < 49 / 25 →
      (∀ n : ℕ, 0 < n →
        probMeanInInterval n = 2 * Phi (Real.sqrt (n : ℝ) / 3) - 1) ∧
      (∀ n : ℕ, 0 < n →
        (19 / 20 ≤ probMeanInInterval n ↔ 35 ≤ n))

end

end awesome_exams.ma212.final.y2019_spring.p3_5
