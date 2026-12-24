module

public import awesome_exams.ma212.final.y2019_spring.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-6

原题面：设某次考试的考生成绩服从正态分布 $X\sim N(\mu,\sigma^2)$，
从中随机地抽取 $36$ 位考生的成绩，算得他们的平均成绩为 $66.5$，
标准差为 $15$ 分。问在显著性水平 $0.05$ 下，是否可以认为这次考试
全体考生的平均成绩为 $70$ 分？并给出具体检验过程。
（注：$\Phi(1.96)=0.975$，$\Phi(1.645)=0.95$，t 分布表
$P\{t(n)\le t_\alpha(n)\}=\alpha$，
$t_{0.95}(35)=1.6896$，$t_{0.975}(35)=2.0301$，
$t_{0.95}(36)=1.6883$，$t_{0.975}(36)=2.0281$。）

独立计算与答案：**可以认为全体考生平均成绩为 $70$ 分**
（在显著性水平 $0.05$ 下不拒绝 $H_0:\mu=70$）。

检验过程：
1. 提出假设：原假设 $H_0:\mu=70$，双侧备择假设
   $H_1:\mu\ne70$；显著性水平 $\alpha=0.05=1/20$。
2. 总体方差未知，取样本容量 $n=36$、样本均值 $\bar x=66.5=133/2$、
   样本标准差 $s=15$，检验统计量在 $H_0:\mu=70$ 下满足
   $$T=\frac{\bar X-70}{S/\sqrt{36}}\sim t(35).$$
3. 观测值：
   $$t=\frac{66.5-70}{15/\sqrt{36}}
     =\frac{-3.5}{15/6}
     =\frac{-3.5}{2.5}
     =-1.4=-\frac75.$$
4. 临界值与 I 类错误率：附表给出下尾分位数 $c=t_{0.975}(35)$ 满足
   $$P\{t(35)\le c\}=0.975=\frac{39}{40},$$
   其近似表值满足 $|c-20301/10000|<1/100$（精确值约 $2.030108$）。
   由 $t(35)$ 密度函数 `tPDF36 35` 的偶对称性可得 `tMeasure36 35` 关于
   原点对称，从而推出 `c` 恰为显著性水平 $1/20$ 的双侧临界值
   （$P(|t(35)|\le c)=19/20$，双侧尾概率 $P(|t(35)|\ge c)=1/20$）；
   耦合正态样本模型 `HasMeanPivotLaw36 36 70 v`，在 $H_0:\mu=70$ 下
   拒绝域 $\{|T|\ge c\}$ 的 I 类错误概率精确等于 $1/20$。
5. 判决：由 $|c-2.0301|<0.01$ 得 $c>2.0201>1.4=7/5=|t|$，故
   观测值落在接受（不拒绝）域内；又因 `tPDF36 35` 处处严格为正，
   双侧临界值唯一，从而 `TwoSidedMeanTestAccepts` 成立且
   `¬ TwoSidedMeanTestRejects`，在水平 $0.05$ 下不拒绝 $H_0:\mu=70$。

形式化命题 `p3_6_stmt`：对任意正总体方差 `v : ℝ≥0`（`0 < v`）与
实数 `c`，在正态样本 $H_0:\mu=70$ 的抽样分布前提
`HasMeanPivotLaw36 36 70 v`、附表下尾分位数前提
`IsLowerQuantileT 35 (39 / 40) c` 与附表近似界
`|c - 20301 / 10000| < 1 / 100` 下，断言：
1. 检验统计量观测值 `tStat36 (133 / 2) 15 36 70 = -(7 / 5)`；
2. 由对称性导出 `IsTwoSidedCriticalT 35 (1 / 20) c`；
3. 在正态样本模型 $H_0:\mu=70$ 下，双侧拒绝域的 I 类错误率精确为 `1 / 20`：
   `(normalSampleLaw36 36 70 v).real {x | c ≤ |meanPivot36 36 70 x|} = 1 / 20`；
4. `|tStat36 (133 / 2) 15 36 70| < c`；
5. `TwoSidedMeanTestAccepts 36 70 (133 / 2) 15 (1 / 20)` 成立且
   `¬ TwoSidedMeanTestRejects 36 70 (133 / 2) 15 (1 / 20)`。
-/

/-- 第 3-6 题：从正态抽样模型与附表下尾分位数 $P(t(35)\le c)=39/40$ 出发，
由 $t(35)$ 密度对称性导出双侧临界值与 $H_0:\mu=70$ 下精确 I 类错误率 $1/20$，
并证明观测值 $-7/5$ 满足 $|t|<c$、不拒绝 $H_0$ 且不落在拒绝域。 -/
abbrev p3_6_stmt : Prop :=
  ∀ (v : ℝ≥0) (c : ℝ),
    0 < v →
    HasMeanPivotLaw36 36 70 v →
    IsLowerQuantileT 35 (39 / 40) c →
    |c - 20301 / 10000| < 1 / 100 →
      tStat36 (133 / 2) 15 36 70 = -(7 / 5) ∧
      IsTwoSidedCriticalT 35 (1 / 20) c ∧
      (normalSampleLaw36 36 70 v).real
        {x : Fin 36 → ℝ | c ≤ |meanPivot36 36 70 x|} = 1 / 20 ∧
      |tStat36 (133 / 2) 15 36 70| < c ∧
      TwoSidedMeanTestAccepts 36 70 (133 / 2) 15 (1 / 20) ∧
      ¬ TwoSidedMeanTestRejects 36 70 (133 / 2) 15 (1 / 20)

end

end awesome_exams.ma212.final.y2019_spring.p3_6
