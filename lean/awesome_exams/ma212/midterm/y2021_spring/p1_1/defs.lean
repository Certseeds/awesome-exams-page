module

import Mathlib.Tactic.Linter.Header

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_1

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-1 的给定对象

原题面：设 $A,B,C$ 是三个事件，则 $\bar A\bar B\bar C$ 表示（ ）
(A) $A,B,C$ 中至少有一个发生；
(B) $A,B,C$ 中恰有两个发生；
(C) $A,B,C$ 中至多有一个发生；
(D) $A,B,C$ 都不发生。

独立核算与答案：$\bar A\bar B\bar C$ 即补事件之交
$A^c\cap B^c\cap C^c$。由 De Morgan 律，
$$A^c\cap B^c\cap C^c=(A\cup B\cup C)^c,$$
其含义是 $A,B,C$ 都不发生，故正确选项为 (D)。
选项 (A) 对应 $A\cup B\cup C$；选项 (B) 对应恰有两个发生的事件；
选项 (C) 对应并集中至多出现一个事件的情形，均与 $\bar A\bar B\bar C$ 不同。
-/

end

end awesome_exams.ma212.midterm.y2021_spring.p1_1
