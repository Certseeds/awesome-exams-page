module

public import awesome_exams.ma212.midterm.y2023_fall.p3_1.defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-1

原题面：$P(A)=0.4$、$P(B)=0.7$。
(1) $A,B$ 互斥吗？(2) 若 $A\cup B=\Omega$，$A,B$ 独立吗？
(3) $\Omega=[0,1]$，$A=[0,0.4]$、$B=[a,b]$，$0\le a\le b\le1$，
若 $A,B$ 独立求 $a,b$。

独立核算与答案：(1) 不互斥，$P(A\cap B)\ge0.1>0$。
(2) 不独立，$P(A\cap B)=0.1\ne0.28=P(A)P(B)$。
(3) 非退化情形解族为 $b=1-3a/2$（$0\le a<0.4$），
另有退化情形 $a=b$ 对任意 $0\le a\le1$ 均独立。
回忆版未给额外条件，故解不唯一。
-/

/-- 解答题 3-1(1)：$P(A)=0.4,P(B)=0.7$ 时 $A,B$ 不互斥，且
$P(A\cap B)\ge1/10$。 -/
abbrev p3_1_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 2 / 5 → P.real B = 7 / 10 →
    ¬ Disjoint A B ∧ 1 / 10 ≤ P.real (A ∩ B)

/-- 解答题 3-1(2)：当 $A\cup B=\Omega$ 时，$P(A\cap B)=1/10$，
故 $A,B$ 不独立。 -/
abbrev p3_1_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 2 / 5 → P.real B = 7 / 10 →
    A ∪ B = Set.univ →
    P.real (A ∩ B) = 1 / 10 ∧
      ¬ (P.real (A ∩ B) = P.real A * P.real B)

/-- 解答题 3-1(3)：单位区间几何概型下，非退化独立解恰为
$b=1-3a/2$（$0\le a<2/5$）；退化情形 $a=b$ 对任意
$0\le a\le1$ 均独立。 -/
abbrev p3_1_3_stmt : Prop :=
  IsProbabilityMeasure unitMeasure31 ∧
  (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → indepGeom31 a b →
    a < 2 / 5 ∧ b = 1 - 3 * a / 2) ∧
  (∀ a : ℝ, 0 ≤ a → a < 2 / 5 →
    indepGeom31 a (1 - 3 * a / 2)) ∧
  (∀ a : ℝ, 0 ≤ a → a ≤ 1 → indepGeom31 a a)

/-- 解答题 3-1 三个小问的合取（前两小问合并为同一个抽象概率空间上的
合取，避免跨宇宙层引用子命题时产生宇宙元变量）。 -/
abbrev p3_1_stmt : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 2 / 5 → P.real B = 7 / 10 →
    (¬ Disjoint A B ∧ 1 / 10 ≤ P.real (A ∩ B)) ∧
      (A ∪ B = Set.univ →
        P.real (A ∩ B) = 1 / 10 ∧
          ¬ (P.real (A ∩ B) = P.real A * P.real B))) ∧
  p3_1_3_stmt

end

end awesome_exams.ma212.midterm.y2023_fall.p3_1
