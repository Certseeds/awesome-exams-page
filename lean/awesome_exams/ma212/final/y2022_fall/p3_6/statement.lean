module

public import awesome_exams.ma212.final.y2022_fall.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-6

原题面：设某次考试的考生成绩服从正态分布，从中随机的抽取 $36$ 位考生的
成绩，算得平均成绩 $66.5$ 分，标准差为 $15$ 分，问在显著性水平 $0.05$ 下，
是否可以认为这次考试全体考生的平均成绩为 $70$ 分？给出检验过程。

独立计算与答案：检验 $H_0:\mu=70$ 对 $H_1:\mu\ne70$，$\sigma$ 未知。
$$t=\frac{66.5-70}{15/\sqrt{36}}=-\frac75=-1.4.$$
自由度 $35$，临界值 $t_{0.975}(35)=2.03$，$|t|=1.4<2.03$，
故在 $\alpha=0.05$ 下不拒绝 $H_0$，可以认为全体考生平均成绩为 $70$ 分。

形式化约定：命题断言检验统计量等于 $-7/5$；
存在 $t(35)$ 的 $0.975$ 分位数 $q$ 且 $7/5<q$（因此 $|t|$ 未落入
双侧拒绝域，不拒绝 $H_0$）；并断言 $|t|<2.03$（附表中给出的临界值）。
-/

/-- 解答题 3-6：平均成绩为 $70$ 分的双侧 $t$ 检验在 $\alpha=0.05$ 下不拒绝 $H_0$。 -/
abbrev p3_6_stmt : Prop :=
  testStatistic36 36 70 66.5 15 = -7 / 5 ∧
    |testStatistic36 36 70 66.5 15| = 7 / 5 ∧
    (∃ q : ℝ,
      IsQuantile (studentT 35) q (39 / 40) ∧ (7 / 5 : ℝ) < q) ∧
    |testStatistic36 36 70 66.5 15| < 203 / 100

end

end awesome_exams.ma212.final.y2022_fall.p3_6
