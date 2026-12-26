module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-2 的给定对象

原题面：三人独立猜测密码，各自猜中的概率分别为 $\frac15,\frac13,\frac14$。
求密码被猜中的概率：(A) $\frac15$；(B) $\frac25$；(C) $\frac35$；(D) $\frac45$。

独立核算与答案：设 $A,B,C$ 分别表示三人猜中密码的事件。三人独立猜测
意味着 $A,B,C$ 相互独立（两两交与三重交的概率均可乘），于是
$$P(A\cup B\cup C)=1-P(A^c\cap B^c\cap C^c)
=1-P(A^c)P(B^c)P(C^c)
=1-\frac45\cdot\frac23\cdot\frac34=\frac35.$$
正确选项为 (C)。这里 `MutuallyIndep3` 记录两两独立及三重交可乘的条件。
原题英文 "probability of getting the password" 未明说是恰有一人还是至少一人
猜中；按选项与答案 $\frac35$，采用“至少一人猜中”的解释。
-/

/-- 三个事件 $A,B,C$ 可测且相互独立（两两交及三重交的概率均等于乘积）。 -/
def MutuallyIndep3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C : Set Ω) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
    P.real (A ∩ B) = P.real A * P.real B ∧
    P.real (A ∩ C) = P.real A * P.real C ∧
    P.real (B ∩ C) = P.real B * P.real C ∧
    P.real (A ∩ B ∩ C) = P.real A * P.real B * P.real C

end

end awesome_exams.ma212.midterm.y2021_spring.p1_2
