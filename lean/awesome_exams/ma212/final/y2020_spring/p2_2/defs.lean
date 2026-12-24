module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_2

@[expose] public section

open MeasureTheory

/-- 事件 `A` 与 `B` 在概率测度 `μ` 下相互独立。 -/
def eventIndep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : Prop :=
  μ.real (A ∩ B) = μ.real A * μ.real B

/-- 条件概率 $P(B\mid A)=\frac{P(A\cap B)}{P(A)}$。 -/
noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : ℝ :=
  μ.real (A ∩ B) / μ.real A

end

end awesome_exams.ma212.final.y2020_spring.p2_2
