module

public import awesome_exams.ma212.midterm.y2021_spring.p1_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-2

原题面：三人独立猜测密码，各自猜中的概率分别为 $\frac15,\frac13,\frac14$。
求密码被猜中的概率：(A) $\frac15$；(B) $\frac25$；(C) $\frac35$；(D) $\frac45$。

独立核算与答案：设 $A,B,C$ 为三人各自猜中的事件，三者相互独立。
则至少一人猜中即 $A\cup B\cup C$，其概率为
$$P(A\cup B\cup C)=1-P(A^c\cap B^c\cap C^c)
=1-\frac45\cdot\frac23\cdot\frac34=1-\frac25=\frac35.$$
故正确选项为 (C)。原题 "probability of getting the password" 按至少一人猜中
（即 $A\cup B\cup C$ 发生）解释。
-/

/-- 选择题 1-2（选项 (C)）：三个相互独立、猜中概率分别为
$\frac15,\frac13,\frac14$ 的事件，其并的概率为 $\frac35$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B C : Set Ω),
    MutuallyIndep3 P A B C →
    P.real A = 1 / 5 →
    P.real B = 1 / 3 →
    P.real C = 1 / 4 →
    P.real (A ∪ B ∪ C) = 3 / 5

end

end awesome_exams.ma212.midterm.y2021_spring.p1_2
