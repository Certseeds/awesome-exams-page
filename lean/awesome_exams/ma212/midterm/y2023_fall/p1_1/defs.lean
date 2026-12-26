module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-1 的给定对象

原题面：事件 $A,B$ 相互独立，且 $A,B$ 中至少一个发生的概率为 $8/9$。
已知 $A$ 发生而 $B$ 不发生的概率等于 $A$ 不发生而 $B$ 发生的概率，
则 $P(A)$ 等于（ ）。
(A) $2/3$；(B) $1/3$；(C) $4/9$；(D) $5/9$。

独立核算与答案：设 $p=P(A)$、$q=P(B)$。由 $A,B$ 独立得
$P(A\cap B)=pq$，于是
$P(A\cap B^c)=p(1-q)$，$P(A^c\cap B)=q(1-p)$。
两者相等给出 $p(1-q)=q(1-p)$，故 $p=q=:t$。又
$\frac89=P(A\cup B)=2t-t^2$，即 $9t^2-18t+8=0$，
解得 $t=2/3$ 或 $4/3$；由 $t\le1$ 得 $t=2/3$。正确选项为 (A)。

建模说明：`indep11` 表示事件 $A,B$ 独立，即 $P(A\cap B)=P(A)P(B)$；
命题在抽象概率空间与可测事件上断言上述推理结果。
-/

/-- 事件 $A,B$ 独立：$P(A\cap B)=P(A)P(B)$。 -/
noncomputable def indep11 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : Prop :=
  P.real (A ∩ B) = P.real A * P.real B

end

end awesome_exams.ma212.midterm.y2023_fall.p1_1
