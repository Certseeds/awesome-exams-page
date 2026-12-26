module

public import awesome_exams.ma212.midterm.y2021_spring.p1_5.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_5

open MeasureTheory

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  intro F hF a x hFa hax
  rcases hF with ⟨μ, hμ, hFeq⟩
  haveI := hμ
  rw [hFeq a] at hFa
  rw [hFeq x]
  have hmono : μ.real (Set.Iic a) ≤ μ.real (Set.Iic x) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hax.le)
  linarith

end

end awesome_exams.ma212.midterm.y2021_spring.p1_5
