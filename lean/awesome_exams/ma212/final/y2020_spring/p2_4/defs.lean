module

public import Mathlib.Data.Set.Defs -- shake: keep
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef -- shake: keep
import Mathlib.Tactic.TypeStar -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_4

@[expose] public section

open MeasureTheory

/-- 三个事件的并 $B_1\cup B_2\cup B_3$。 -/
def union3 {Ω : Type*} (B1 B2 B3 : Set Ω) : Set Ω :=
  B1 ∪ B2 ∪ B3

end

end awesome_exams.ma212.final.y2020_spring.p2_4
