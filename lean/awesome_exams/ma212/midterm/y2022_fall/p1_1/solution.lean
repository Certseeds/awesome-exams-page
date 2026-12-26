module

public import awesome_exams.ma212.midterm.y2022_fall.p1_1.statement

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_1

open MeasureTheory

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro Ω _ P _ A B _ _ hdisj _
  have hAB : A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hcompl : Aᶜ ∪ Bᶜ = Set.univ := by
    rw [← Set.compl_inter, hAB, Set.compl_empty]
  rw [hcompl]
  exact probReal_univ

end

end awesome_exams.ma212.midterm.y2022_fall.p1_1
