module

public import awesome_exams.ma212.midterm.y2021_spring.p1_4.statement
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_4

open MeasureTheory

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  intro μ _ z
  unfold maxLaw14 idPair14
  have hmeas : Measurable (fun p : ℝ × ℝ => max p.1 p.2) :=
    measurable_fst.max measurable_snd
  rw [map_measureReal_apply hmeas measurableSet_Iic]
  have hpre : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Set.Iic z =
      Set.Iic z ×ˢ Set.Iic z := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod]
    constructor
    · intro h
      exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact max_le h1 h2
  rw [hpre, measureReal_prod_prod]
  ring

end

end awesome_exams.ma212.midterm.y2021_spring.p1_4
