module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-5 的给定对象

题面：系统中部件 I 和 II 并联（II 支路上有开关），两者寿命均为 $10$；若原件
失效，系统自动用备件替换，但替换出错的概率为 $0.1$。求整个系统寿命的期望。

这里把试验结果简化为 `Bool`：`true` 表示替换成功（注意按题意“替换出错概率
$0.1$”，成功概率 $0.9$），`false` 表示替换出错。`systemMeasure25` 是相应的
两点概率测度；`lifetime25` 为系统总寿命：成功时两段寿命相加 $10+10=20$，
失败时仅 $10$。
-/

/-- 系统替换结果的两点概率测度：成功概率 $0.9$，失败概率 $0.1$。 -/
noncomputable def systemMeasure25 : Measure Bool :=
  ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac true +
    ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac false

/-- 系统总寿命（小时）：替换成功时 $20$，失败时 $10$。 -/
def lifetime25 (success : Bool) : ℝ :=
  if success then 20 else 10

end

end awesome_exams.ma212.final.y2023_spring.p2_5
