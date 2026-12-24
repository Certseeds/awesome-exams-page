module

import Mathlib.Tactic.TypeStar
public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-1 的给定对象

原题面：已知 $P(A)=\frac14$，$P(BC\mid A)=\frac18$，则事件 $A,B,C$
至少有一个不发生的概率是 ______。

独立核算：条件概率定义给出
$P(BC\mid A)=\frac{P(A\cap B\cap C)}{P(A)}$，故
$P(A\cap B\cap C)=\frac14\cdot\frac18=\frac1{32}$。
于是 $A,B,C$ 至少有一个不发生的概率为
$1-P(A\cap B\cap C)=1-\frac1{32}=\frac{31}{32}$。
-/

/-- 实值条件概率
$P(t\mid s)=\frac{P(s\cap t)}{P(s)}$（由 `Measure.real` 与商定义）。 -/
noncomputable def condProbReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (t s : Set Ω) : ℝ :=
  μ.real (s ∩ t) / μ.real s

end

end awesome_exams.ma212.final.y2021_fall.p2_1
