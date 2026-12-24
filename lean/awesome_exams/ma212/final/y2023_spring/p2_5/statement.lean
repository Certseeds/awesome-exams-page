module

public import awesome_exams.ma212.final.y2023_spring.p2_5.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-5

原题面：假设在系统中，I 和 II（两者并联，II 支路上有个开关）备件的寿命都是
$10$；如果原件失效，系统将自动用其备件替换，但替换出错的概率为 $0.1$，
则整个系统的寿命期望为 $\underline{\quad\quad\quad}$。

独立计算：系统总寿命 $L$ 取两个值：替换成功（概率 $0.9$）时两段寿命相加
$L=10+10=20$；替换出错（概率 $0.1$）时系统在第一次失效后即停止，$L=10$。
故
$$E(L)=0.9\times20+0.1\times10=18+1=19.$$
答案：$19$（小时）。
-/

/-- 2-5 题：该替换模型的系统寿命期望为 $19$ 小时。 -/
abbrev p2_5_stmt : Prop :=
  IsProbabilityMeasure systemMeasure25 ∧
    ∫ b : Bool, lifetime25 b ∂systemMeasure25 = 19

end

end awesome_exams.ma212.final.y2023_spring.p2_5
