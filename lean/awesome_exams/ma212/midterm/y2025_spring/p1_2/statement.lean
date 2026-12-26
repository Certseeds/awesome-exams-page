module

public import awesome_exams.ma212.midterm.y2025_spring.p1_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-2

原题面：随机事件 $A$ 和 $B$ 满足 $P(A)=P(B)=\frac12$ 且 $P(A\cup B)=1$，
判断以下哪一项正确：
(A) $A\cup B=\Omega$；
(B) $P(A-B)=0$；
(C) $P(A\cup \bar B)=1$；
(D) $A\cap B=\emptyset$。

独立核算与答案：由容斥得
$P(A\cap B)=P(A)+P(B)-P(A\cup B)=0$。
(B) 实际为 $P(A\setminus B)=\frac12\ne0$；
(C) 实际为 $P(A\cup B^c)=\frac12\ne1$；
(A) 的集合等式不能由概率为 $1$ 推出。
故选 (D)，严格表述为概率结论 $P(A\cap B)=0$。

说明：题面选项 (D) 字面上是集合等式 $A\cap B=\emptyset$，一般概率空间中只能
推出 $P(A\cap B)=0$（零测集未必为空）。本命题采用概率版本；在有限等可能
样本空间中二者等价。
-/

/-- 选择题 1-2：由题设推出 $P(A\cap B)=0$（选项 (D) 的概率结论）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 1 / 2 → P.real B = 1 / 2 → P.real (A ∪ B) = 1 →
    interProb12 P A B = 0

end

end awesome_exams.ma212.midterm.y2025_spring.p1_2
