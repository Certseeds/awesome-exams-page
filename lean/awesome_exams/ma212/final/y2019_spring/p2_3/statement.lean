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

推导过程：
设标准化枢轴量 $Z=(\bar x-\mu)/\mathrm{se}$ 服从关于原点对称且开集正测度的
概率分布 `pivot`（正态总体下，方差已知时为 $N(0,1)$，方差未知时为
$t(n-1)$），显著性水平 $\alpha=1-0.9=1/10$，双侧等尾分位数
$q_{\mathrm{low}},q_{\mathrm{high}}$ 满足
$$P(Z\le q_{\mathrm{low}})=\frac\alpha2=\frac1{20},\qquad
  P(Z\ge q_{\mathrm{high}})=\frac\alpha2=\frac1{20}.$$
1. 由分布对称性 `pivot.map (-·) = pivot`，有
   $$P(Z\le -q_{\mathrm{high}})=P(Z\ge q_{\mathrm{high}})
     =\frac1{20}=P(Z\le q_{\mathrm{low}}).$$
   由开集正测度知分布函数 $a\mapsto P(Z\le a)$ 严格递增，故
   $$q_{\mathrm{low}}=-q_{\mathrm{high}}.$$
2. 由对称性与总概率为 $1$ 得 $P(Z\ge 0)\ge 1/2$；又
   $P(Z\ge q_{\mathrm{high}})=1/20<1/2$，故 $q_{\mathrm{high}}>0$，
   从而 $q_{\mathrm{low}}<q_{\mathrm{high}}$。
3. 由标准误 $\mathrm{se}>0$，接受域不等式
   $q_{\mathrm{low}}\le(\bar x-\mu)/\mathrm{se}\le q_{\mathrm{high}}$
   等价于
   $$\bar x-q_{\mathrm{high}}\,\mathrm{se}\le\mu
     \le\bar x-q_{\mathrm{low}}\,\mathrm{se}.$$
   区间非空，故端点为
   $$L=\bar x-q_{\mathrm{high}}\,\mathrm{se},\qquad
     U=\bar x-q_{\mathrm{low}}\,\mathrm{se}
      =\bar x+q_{\mathrm{high}}\,\mathrm{se}=2\bar x-L.$$
4. 代入 $\bar x=9$、$L=38/5$ 得
   $$U=2\times 9-\frac{38}{5}=\frac{52}{5}=10.4.$$

形式化命题 `p2_3_stmt`：对任意对称且开集正测度的枢轴分布 `pivot`、
标准误 `se`、等尾分位数 `qLow, qHigh` 以及置信区间端点 `L, U`，若
`IsTwoSidedMeanConfidenceInterval pivot (1 / 10) 9 se qLow qHigh L U`
且 `L = 38 / 5`，则 `U = 52 / 5`。
（前提非空可满足：标准正态分布 $N(0,1)$ 满足 `IsSymmetricPivot`，
取其等尾 $0.05$ 分位数与相应标准误即得具体实例。）
-/

/-- 第 2-3 题：置信度 $0.9$（$\alpha=1/10$）的双侧等尾均值置信区间，
由对称枢轴分布与等尾分位数推出对称性，在 $\bar x=9$、$L=38/5$ 时
推出上限 $U=52/5$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (pivot : Measure ℝ) (se qLow qHigh L U : ℝ),
    IsTwoSidedMeanConfidenceInterval pivot (1 / 10) 9 se qLow qHigh L U →
    L = 38 / 5 →
    U = 52 / 5

end

end awesome_exams.ma212.final.y2019_spring.p2_3
