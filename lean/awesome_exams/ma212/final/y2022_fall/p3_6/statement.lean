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

独立计算与答案：检验 $H_0:\mu=70$ 对 $H_1:\mu\ne70$，$\sigma$ 未知，显著性水平
$\alpha=0.05$。观测统计量
$$t=\frac{66.5-70}{15/\sqrt{36}}=-\frac75=-1.4.$$
设 $q$ 为 $t(35)$ 的精确 $0.975$ 下分位数（附表值 $t_{0.975}(35)\approx2.03$）。
在 $H_0:\mu=70$ 与标准 $t(35)$ 枢轴分布前提下，双侧拒绝域 $\{|T|>q\}$ 的精确
犯第一类错误概率等于 $\alpha=1/20$；且由无条件估计得 $7/5<q$，故 $|t|=7/5$
未落入拒绝域，在 $\alpha=0.05$ 下不拒绝 $H_0$，可以认为全体考生平均成绩为 $70$ 分。

形式化约定：命题断言观测统计量等于 $-7/5$（绝对值 $7/5$），存在精确 $t(35)$ 的
$0.975$ 下分位数 $q$，且对任意此类精确分位数 $q$：
1. 在 $H_0:\mu=70$ 与标准 $t(35)$ 枢轴分布前提下，双侧拒绝域 `{|T| > q}` 的精确
   犯第一类错误概率等于显著性水平 `1 / 20`；
2. 无条件成立 `7 / 5 < q`，故不拒绝 $H_0$（`¬ rejectObserved36 q`）。
-/

/-- 解答题 3-6：平均成绩为 $70$ 分的双侧 $t$ 检验在 $\alpha=0.05$ 下具有精确
第一类错误概率 $1/20$，且观测值 $|t|=7/5<q$，不拒绝 $H_0$。 -/
abbrev p3_6_stmt : Prop :=
  testStatistic36 36 70 66.5 15 = -7 / 5 ∧
    |testStatistic36 36 70 66.5 15| = 7 / 5 ∧
    (∃ q : ℝ, IsQuantile (studentT 35) q (39 / 40)) ∧
    (∀ q : ℝ, IsQuantile (studentT 35) q (39 / 40) →
      (7 / 5 : ℝ) < q ∧
        ¬ rejectObserved36 q ∧
        (∀ (μ σ2 : ℝ), 0 < σ2 → H0_36 μ →
          HasStudentTPivotLaw36 μ σ2 →
            (normalSample36 μ σ2).real (rejectRegion36 q) = alpha36))

end

end awesome_exams.ma212.final.y2022_fall.p3_6
