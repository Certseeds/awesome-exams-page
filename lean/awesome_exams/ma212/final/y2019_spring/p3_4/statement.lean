module

public import awesome_exams.ma212.final.y2019_spring.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-4

原题面：设总体 $X\sim N(\mu,\sigma^2)$，$\mu,\sigma^2$ 均未知，
$X_1,X_2,\cdots,X_n$ 为 $X$ 的样本，$\bar X,S^2$ 分别为样本均值、
样本方差。给定置信水平 $1-\alpha$，试导出：
(A) $\mu$ 的置信水平为 $1-\alpha$ 的单侧置信下限；
(B) $\sigma^2$ 的置信水平为 $1-\alpha$ 的单侧置信上限。

独立计算与答案：

**(A) $\mu$ 的单侧置信下限。**
样本独立同分布于 $N(\mu,\sigma^2)$ 时，枢轴量
$$T=\frac{\bar X-\mu}{S/\sqrt n}\sim t(n-1),$$
其中 $\bar X$ 为样本均值、$S^2$ 为无偏样本方差
$\frac1{n-1}\sum_i(X_i-\bar X)^2$、$S=\sqrt{S^2}$（取 $n\ge2$）。
设 $c=t_{1-\alpha}(n-1)$ 为 $t(n-1)$ 分布的下尾 $1-\alpha$ 分位数：
$$P\{T\le c\}=1-\alpha.$$
事件 $\{T\le c\}$ 即
$$\frac{\bar X-\mu}{S/\sqrt n}\le c
  \iff \mu\ge \bar X-c\frac{S}{\sqrt n}.$$
故置信水平为 $1-\alpha$ 的 $\mu$ 单侧置信下限为
$$L=\bar X-\frac{t_{1-\alpha}(n-1)\,S}{\sqrt n}.$$
其置信水平含义是：在正态样本联合分布 `normalSampleLaw n μ v`
（$v=\sigma^2$）下，事件 $\{T\le c\}$（等价于对观测样本算出的下限
$L\le\mu$）的概率恰为 $1-\alpha$；这正是命题中第一条概率等式。

**(B) $\sigma^2$ 的单侧置信上限。**
枢轴量
$$W=\frac{(n-1)S^2}{\sigma^2}\sim\chi^2(n-1).$$
设 $d=\chi^2_\alpha(n-1)$ 为 $\chi^2(n-1)$ 分布的下尾 $\alpha$
分位数：$d>0$ 且
$$P\{W<d\}=\alpha,\qquad P\{W\ge d\}=1-\alpha.$$
事件 $\{W\ge d\}$ 即
$$\frac{(n-1)S^2}{\sigma^2}\ge d
  \iff \sigma^2\le\frac{(n-1)S^2}{d}.$$
故置信水平为 $1-\alpha$ 的 $\sigma^2$ 单侧置信上限为
$$U=\frac{(n-1)S^2}{\chi^2_\alpha(n-1)}.$$
其置信水平含义是：在正态样本联合分布下事件
$\{W\ge d\}$（等价于 $\sigma^2\le U$）的概率为 $1-\alpha$；
命题中同时断言样本模型下的概率与 $\chi^2(n-1)$ 分布在
$[d,\infty)$ 上的概率均为 $1-\alpha$。

约定说明：
- 本卷 3-6 注采用下尾定义 $P\{t(n)\le t_\alpha(n)\}=\alpha$，
  因此 (A) 的下侧分位数取 $t_{1-\alpha}(n-1)$；
- 若按上尾定义 $P\{T>t_\alpha\}=\alpha$，公式等价写成
  $\bar X+t_\alpha(n-1)S/\sqrt n$；
- (B) 若 $\chi^2_\alpha$ 按上尾分位数定义，则 $d$ 对应
  $\chi^2_{1-\alpha}(n-1)$，上限形式不变。

形式化命题结构：
- `p3_4_1_stmt`：对 $n\ge2$、$\alpha\in(0,1)$、$\mu\in\mathbb R$、
  $v>0$ 与 $t(n-1)$ 下尾分位数 $c$，在标准抽样分布假设
  `HasMeanPivotLaw n μ v` 下，
  1. 样本联合分布下枢轴事件 $\{T\le c\}$ 的概率为 $1-\alpha$；
  2. 对任意观测样本 $x$（$S>0$），枢轴不等式
     $(\bar x-\mu')/(s/\sqrt n)\le c$ 等价于
     `lowerConfLimitMean n x c ≤ μ'`，且满足该等价式的下界 $L$
     唯一等于 `lowerConfLimitMean n x c`。
- `p3_4_2_stmt`：对 $n\ge2$、$\alpha\in(0,1)$、$\mu\in\mathbb R$、
  $v>0$ 与 $\chi^2(n-1)$ 下尾 $\alpha$ 分位数 $d$，在标准抽样分布
  假设 `HasVarPivotLaw n μ v` 下，
  1. 样本联合分布下事件 $\{W\ge d\}$ 的概率为 $1-\alpha$；
  2. $\chi^2(n-1)$ 分布给出 $P\{W\ge d\}=1-\alpha$；
  3. 对任意观测样本 $x$（$S^2>0$）与任意 $\sigma^2>0$，
     $d\le(n-1)S^2/\sigma^2$ 等价于
     $\sigma^2\le$ `upperConfLimitVar n x d`，且满足该等价式的
     上界 $U$ 唯一等于 `upperConfLimitVar n x d`。
- `p3_4_stmt` 为两小问合取。

上述 `HasMeanPivotLaw` 与 `HasVarPivotLaw` 是正态抽样分布的标准
定理作为显式模型谓词，其前提在 $n\ge2$、$v>0$ 时非空可满足，
且不包含待导出的置信限公式或结论。
-/

/-- 第 3-4(A) 题：$\mu$ 的置信水平 $1-\alpha$ 的单侧置信下限为
$\bar X-c\,S/\sqrt n$，其中 $c$ 是 $t(n-1)$ 的下尾 $1-\alpha$ 分位数；
并断言样本模型下接受事件概率为 $1-\alpha$ 与下限的唯一性。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (α μ : ℝ) (v : ℝ≥0) (c : ℝ),
    0 < α → α < 1 → 0 < v →
    IsTLowerQuantile ((n : ℝ) - 1) (1 - α) c →
    HasMeanPivotLaw n μ v →
      ((normalSampleLaw n μ v).real
          {x : Fin n → ℝ | meanPivot n μ x ≤ c} = 1 - α) ∧
      ∀ (x : Fin n → ℝ), 0 < sampleSd34 n x →
        (∀ μ' : ℝ,
          meanPivot n μ' x ≤ c ↔ lowerConfLimitMean n x c ≤ μ') ∧
        (∀ L : ℝ,
          (∀ μ' : ℝ, meanPivot n μ' x ≤ c ↔ L ≤ μ') →
          L = lowerConfLimitMean n x c)

/-- 第 3-4(B) 题：$\sigma^2$ 的置信水平 $1-\alpha$ 的单侧置信上限为
$(n-1)S^2/d$，其中 $d$ 是 $\chi^2(n-1)$ 的下尾 $\alpha$ 分位数；
并断言样本模型与 $\chi^2$ 模型下接受事件概率为 $1-\alpha$ 与上限的唯一性。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (α μ : ℝ) (v : ℝ≥0) (d : ℝ),
    0 < α → α < 1 → 0 < v →
    IsChiSqLowerQuantile ((n : ℝ) - 1) α d →
    HasVarPivotLaw n μ v →
      ((normalSampleLaw n μ v).real
          {x : Fin n → ℝ | d ≤ varPivot n v x} = 1 - α) ∧
      ((chiSqMeasure ((n : ℝ) - 1)).real (Set.Ici d) = 1 - α) ∧
      ∀ (x : Fin n → ℝ), 0 < sampleVar34 n x →
        (∀ v' : ℝ≥0, 0 < v' →
          (d ≤ varPivot n v' x ↔
            (v' : ℝ) ≤ upperConfLimitVar n x d)) ∧
        (∀ U : ℝ,
          (∀ v' : ℝ≥0, 0 < v' →
            (d ≤ varPivot n v' x ↔ (v' : ℝ) ≤ U)) →
          U = upperConfLimitVar n x d)

/-- 第 3-4 题总命题：(A)(B) 两问结论同时成立。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.final.y2019_spring.p3_4
