module

public import awesome_exams.ma212.midterm.y2023_fall.p1_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-1

原题面：事件 $A,B$ 相互独立，且 $A,B$ 中至少一个发生的概率为 $8/9$。
已知 $A$ 发生而 $B$ 不发生的概率等于 $A$ 不发生而 $B$ 发生的概率，
则 $P(A)$ 等于（ ）
(A) $2/3$；(B) $1/3$；(C) $4/9$；(D) $5/9$。

独立核算与答案：由 $P(A\cap B^c)=P(A^c\cap B)$ 与独立性得
$P(A)=P(B)=p$，再由 $2p-p^2=8/9$ 与 $p\le1$ 得 $p=2/3$。
故正确选项为 (A)。
-/

/-- 选择题 1-1（选项 (A)）：独立且满足题设两概率相等的条件下，
$P(A)=2/3$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    indep11 P A B →
    P.real (A ∩ Bᶜ) = P.real (Aᶜ ∩ B) →
    P.real (A ∪ B) = 8 / 9 →
    P.real A = 2 / 3

end

end awesome_exams.ma212.midterm.y2023_fall.p1_1
