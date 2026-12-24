module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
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

建模约定（标准双侧均值置信区间模型，由枢轴量与半宽构造）：
- `pivot : Measure ℝ` 是标准化枢轴量
  $$Z=\frac{\bar x-\mu}{\mathrm{se}}$$
  的概率分布；
- `se > 0` 是标准误（如方差已知时 $\mathrm{se}=\sigma/\sqrt n$；
  方差未知时 $\mathrm{se}=S/\sqrt n$，此时
  `pivot = tMeasure (n-1)`）；
- `IsTwoSidedCriticalValue pivot α q` 表示 `q>0` 是显著性水平 `α`
  下的双侧等尾临界值：
  $$P_{\mathrm{pivot}}\{|Z|\le q\}=1-\alpha,$$
  即置信区间对应的枢轴接受域覆盖概率为 $1-\alpha$；
- `IsTwoSidedMeanConfidenceInterval pivot α xbar se q L U` 表示
  $\mu$ 的双侧置信区间 $[L,U]$ 是由接受域
  $$\{ \mu : |(\bar x-\mu)/\mathrm{se}|\le q\}$$
  构造出的两端点，即对所有 $\mu$ 有
  $$|(\bar x-\mu)/\mathrm{se}|\le q \iff L\le\mu\le U.$$
  由 $q>0,\ \mathrm{se}>0$ 该接受域是闭区间
  $[\bar x-q\,\mathrm{se},\ \bar x+q\,\mathrm{se}]$，端点为
  $\bar x\pm w$（半宽 $w=q\,\mathrm{se}$）。
- 置信度 $0.9$ 对应显著性水平 $\alpha=1-0.9=0.1$，其含义是
  $P\{|Z|\le q\}=1-\alpha=0.9$；该概率条件决定半宽
  $w=q\,\mathrm{se}$，但不改变区间的对称构造。
- 此定义不预设 $L+U=2\bar x$ 或答案 $10.4$：对称性与端点是接受域
  不等式与概率覆盖条件推出的结果。
-/

/-- `q>0` 是枢轴分布 `pivot` 在显著性水平 `α` 下的双侧临界值：
`pivot.real {z | |z| ≤ q} = 1 - α`。 -/
def IsTwoSidedCriticalValue (pivot : Measure ℝ) (α q : ℝ) : Prop :=
  0 < q ∧ pivot.real {z : ℝ | |z| ≤ q} = 1 - α

/-- 标准双侧均值置信区间：枢轴分布 `pivot` 满足概率测度与双侧覆盖概率
$P(|Z|\le q)=1-\alpha$，标准误 `se>0`，区间 `[L,U]` 是接受域
$\{\mu: |(\bar x-\mu)/\mathrm{se}|\le q\}$ 的两端点。 -/
def IsTwoSidedMeanConfidenceInterval
    (pivot : Measure ℝ) (α xbar se q L U : ℝ) : Prop :=
  IsProbabilityMeasure pivot ∧
  0 < α ∧ α < 1 ∧
  IsTwoSidedCriticalValue pivot α q ∧
  0 < se ∧
  ∀ μ : ℝ, |(xbar - μ) / se| ≤ q ↔ L ≤ μ ∧ μ ≤ U

end

end awesome_exams.ma212.final.y2019_spring.p2_3
