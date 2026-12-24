module

public import awesome_exams.ma212.final.y2019_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 填空题 2-3

原题面：设 $x_1,x_2,\cdots,x_n$ 为来自总体 $x\sim N(\mu,\sigma^2)$
的样本值，其均值为 $\bar x=9.0$。若参数 $\mu$ 的置信度为 $0.9$ 的
双侧置信区间的下限为 $7.6$，则其双侧置信上限为
$\underline{\quad\quad\quad}$。

独立计算与答案：**$10.4$**（即 $52/5$）。

由标准双侧均值置信区间的枢轴模型：设标准化枢轴量
$Z=(\bar x-\mu)/\mathrm{se}$ 服从概率分布 `pivot`，标准误
$\mathrm{se}>0$，双侧临界值 $q>0$ 满足覆盖概率
$P(|Z|\le q)=1-\alpha$。置信度为 $0.9$ 即 $1-\alpha=0.9$，
故 $\alpha=0.1=1/10$。参数 $\mu$ 的置信区间是接受域
$$\{\mu: |(\bar x-\mu)/\mathrm{se}|\le q\}$$
的两端点。因为 $q>0,\mathrm{se}>0$，
$$|(\bar x-\mu)/\mathrm{se}|\le q
  \iff \bar x-q\,\mathrm{se}\le\mu\le\bar x+q\,\mathrm{se},$$
故区间端点为
$$L=\bar x-w,\qquad U=\bar x+w,\qquad w=q\,\mathrm{se}>0.$$
题给 $\bar x=9.0$、下限 $L=7.6$，于是半宽
$$w=\bar x-L=9.0-7.6=1.4,$$
从而双侧置信上限
$$U=\bar x+w=9.0+1.4=10.4=\frac{52}{5}.$$
置信度 $0.9$ 的作用是确定临界值 $q$（从而决定 $w=q\,\mathrm{se}$），
不影响上下限关于 $\bar x$ 对称这一构造结论。

形式化命题 `p2_3_stmt`：对任意枢轴分布 `pivot`、显著性水平
$\alpha$、样本均值 $\bar x$、标准误 $\mathrm{se}$、双侧临界值 $q$
及由接受域构造的置信区间端点 $L,U$，若
`IsTwoSidedMeanConfidenceInterval pivot α xbar se q L U`
（含概率测度、覆盖概率 $P(|Z|\le q)=1-\alpha$、$\mathrm{se}>0$ 与
接受域等价关系），且 $\alpha=1/10$、$\bar x=9$、$L=38/5$（即 $7.6$），
则 $U=52/5$（即 $10.4$）。
-/

/-- 第 2-3 题：置信度 $0.9$ 的标准双侧均值置信区间，在样本均值
$9.0$ 与下限 $7.6$ 已知时，上限由枢轴接受域模型推出为 $10.4$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (pivot : Measure ℝ) (α xbar se q L U : ℝ),
    IsTwoSidedMeanConfidenceInterval pivot α xbar se q L U →
    α = 1 / 10 →
    xbar = 9 →
    L = 38 / 5 →
    U = 52 / 5

end

end awesome_exams.ma212.final.y2019_spring.p2_3
