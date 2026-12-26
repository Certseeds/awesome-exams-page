module

public import Mathlib.Data.Set.Operations
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_1

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-1

原题面：设 $A,B,C$ 是三个事件，则 $\bar A\bar B\bar C$ 表示（ ）
(A) $A,B,C$ 中至少有一个发生；
(B) $A,B,C$ 中恰有两个发生；
(C) $A,B,C$ 中至多有一个发生；
(D) $A,B,C$ 都不发生。

独立核算与答案：$\bar A\bar B\bar C$ 是补事件之交 $A^c\cap B^c\cap C^c$。
由 De Morgan 律
$$A^c\cap B^c\cap C^c=(A\cup B\cup C)^c,$$
即 $A,B,C$ 都不发生，故正确选项为 (D)。
-/

/-- 选择题 1-1（选项 (D)）：三事件补集之交等于三事件并集之补集。 -/
abbrev p1_1_stmt : Prop :=
  ∀ {Ω : Type*} (A B C : Set Ω),
    Aᶜ ∩ Bᶜ ∩ Cᶜ = (A ∪ B ∪ C)ᶜ

end

end awesome_exams.ma212.midterm.y2021_spring.p1_1
