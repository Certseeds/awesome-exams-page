module

public import awesome_exams.ma212.final.y2022_spring.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_1

open MeasureTheory

public section

theorem p1_1 : p1_1_stmt := by
  intro Ω _ μ _ A B C hA hB hC hpair
  obtain ⟨hAB, hAC, hBC⟩ := hpair
  unfold mutualIndep optionA indepEvents
  simp only [Set.inter_assoc, mul_assoc]
  rw [hBC]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨⟨hAB, hAC, hBC⟩, h⟩

end

end awesome_exams.ma212.final.y2022_spring.p1_1
