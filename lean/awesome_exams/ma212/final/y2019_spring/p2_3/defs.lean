module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-3 的给定对象

原题面：设 $x_1,x_2,\cdots,x_n$ 为来自总体 $x\sim N(\mu,\sigma^2)$
的样本值，其均值为 $\bar x=9.0$。若参数 $\mu$ 的置信度为 $0.9$ 的
双侧置信区间的下限为 $7.6$，则其双侧置信上限为
$\underline{\quad\quad\quad}$。

建模约定（对称枢轴分布与双侧等尾分位数模型）：
- `pivot : Measure ℝ` 是标准化枢轴量
  $$Z=\frac{\bar x-\mu}{\mathrm{se}}$$
  的概率分布；
- `IsSymmetricPivot pivot` 刻画 `pivot` 为关于原点对称且开集正测度的
  概率分布（例如标准正态分布 $N(0,1)$ 或任意正自由度 $t$ 分布）：
  `IsProbabilityMeasure pivot`、`Measure.IsOpenPosMeasure pivot`
  以及 `pivot.map (fun z : ℝ => -z) = pivot`；
- `IsEqualTailQuantiles pivot α qLow qHigh` 刻画显著性水平 `α` 下的
  等尾双侧分位数：
  $$P_{\mathrm{pivot}}(Z\le q_{\mathrm{low}})=\frac\alpha2,\qquad
    P_{\mathrm{pivot}}(Z\ge q_{\mathrm{high}})=\frac\alpha2.$$
  此处不预设 $q_{\mathrm{low}}=-q_{\mathrm{high}}$ 或
  $q_{\mathrm{high}}>0$，而是由枢轴分布的对称性、开集正测度与
  $\alpha\in(0,1)$ 严格推出；
- `IsTwoSidedMeanConfidenceInterval pivot α xbar se qLow qHigh L U`
  定义由等尾接受域
  $$\{\mu : q_{\mathrm{low}}\le(\bar x-\mu)/\mathrm{se}\le q_{\mathrm{high}}\}$$
  给出的均值双侧置信区间 $[L,U]$：对所有 $\mu$ 有
  $$q_{\mathrm{low}}\le(\bar x-\mu)/\mathrm{se}\le q_{\mathrm{high}}
    \iff L\le\mu\le U.$$
- 置信度 $0.9$ 对应显著性水平 $\alpha=1-0.9=1/10$；
  由对称性与等尾条件推出 $q_{\mathrm{low}}=-q_{\mathrm{high}}<0<q_{\mathrm{high}}$，
  进而推出 $L=\bar x-q_{\mathrm{high}}\,\mathrm{se}$、
  $U=\bar x+q_{\mathrm{high}}\,\mathrm{se}$ 及 $L+U=2\bar x$。
-/

/-- 关于原点对称且开集正测度的概率枢轴分布
（例如 $N(0,1)$ 或 $t(\nu)$）。 -/
def IsSymmetricPivot (pivot : Measure ℝ) : Prop :=
  IsProbabilityMeasure pivot ∧
  Measure.IsOpenPosMeasure pivot ∧
  pivot.map (fun z : ℝ => -z) = pivot

/-- `(qLow, qHigh)` 是枢轴分布 `pivot` 在显著性水平 `α` 下的等尾双侧分位数：
下尾概率 $P(Z\le q_{\mathrm{low}})=\alpha/2$，
上尾概率 $P(Z\ge q_{\mathrm{high}})=\alpha/2$。
不预设 $q_{\mathrm{low}}=-q_{\mathrm{high}}$ 或 $q_{\mathrm{high}}>0$。 -/
def IsEqualTailQuantiles (pivot : Measure ℝ) (α qLow qHigh : ℝ) : Prop :=
  pivot.real (Set.Iic qLow) = α / 2 ∧
  pivot.real (Set.Ici qHigh) = α / 2

/-- 双侧等尾均值置信区间：对称且开集正测度的概率枢轴分布 `pivot`、
显著性水平 `α ∈ (0, 1)` 下的等尾双侧分位数 `(qLow, qHigh)`、
标准误 `se > 0`，区间 `[L, U]` 由接受域
$\{\mu : q_{\mathrm{low}}\le(\bar x-\mu)/\mathrm{se}\le q_{\mathrm{high}}\}$
确定。 -/
def IsTwoSidedMeanConfidenceInterval
    (pivot : Measure ℝ) (α xbar se qLow qHigh L U : ℝ) : Prop :=
  IsSymmetricPivot pivot ∧
  0 < α ∧ α < 1 ∧
  IsEqualTailQuantiles pivot α qLow qHigh ∧
  0 < se ∧
  ∀ μ : ℝ,
    (qLow ≤ (xbar - μ) / se ∧ (xbar - μ) / se ≤ qHigh) ↔
      (L ≤ μ ∧ μ ≤ U)

end

end awesome_exams.ma212.final.y2019_spring.p2_3
