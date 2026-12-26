module

import Mathlib.Tactic.Linter.Header

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_1

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-1 的给定对象

原题面：设事件 $A$ 与 $B$ 互斥，则下列哪一项正确？
(A) $P(\overline{A B})=0$；
(B) $P(A B)=P(A)P(B)$；
(C) $P(A)=1-P(B)$；
(D) $P(\bar A\cup\bar B)=1$。

独立核算与答案：由 $A,B$ 互斥得 $A\cap B=\varnothing$，
故由 De Morgan 律
$$\bar A\cup\bar B=\overline{A\cap B}=\overline{\varnothing}=\Omega,$$
从而 $P(\bar A\cup\bar B)=P(\Omega)=1$，即 (D) 正确。
其余选项并非普遍成立：(A) 对互斥事件 $AB=\varnothing$，
其补事件概率为 $1$ 而非 $0$；(B) 需要独立性且一般与互斥矛盾
（除非某个概率为 $0$）；(C) 仅在 $P(A\cup B)=1$ 时成立。
-/

end

end awesome_exams.ma212.midterm.y2022_fall.p1_1
