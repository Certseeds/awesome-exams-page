module

public import awesome_exams.ma212.final.y2020_spring.p2_4.statement
import Aesop.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_4

public section

open MeasureTheory

theorem p2_4 : p2_4_stmt := by
  intro Ω _ μ _ B1 B2 B3 h1 h2 h3 hp1 hp2 hp3 hp12 hp13 hp23
  unfold union3
  have h123 : μ.real (B1 ∩ B2 ∩ B3) = 0 := by
    apply measureReal_mono_null (s₁ := B1 ∩ B2 ∩ B3) (s₂ := B1 ∩ B2)
    · intro x hx; exact hx.1
    · exact hp12
  have h12 : μ.real (B1 ∪ B2) + μ.real (B1 ∩ B2) = μ.real B1 + μ.real B2 :=
    measureReal_union_add_inter h2
  have hU : μ.real ((B1 ∪ B2) ∪ B3) + μ.real ((B1 ∪ B2) ∩ B3) =
      μ.real (B1 ∪ B2) + μ.real B3 :=
    measureReal_union_add_inter h3
  have hinter_eq : (B1 ∪ B2) ∩ B3 = (B1 ∩ B3) ∪ (B2 ∩ B3) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have htriple_eq : (B1 ∩ B3) ∩ (B2 ∩ B3) = B1 ∩ B2 ∩ B3 := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hI : μ.real ((B1 ∩ B3) ∪ (B2 ∩ B3)) + μ.real ((B1 ∩ B3) ∩ (B2 ∩ B3)) =
      μ.real (B1 ∩ B3) + μ.real (B2 ∩ B3) :=
    measureReal_union_add_inter (h2.inter h3)
  rw [hinter_eq] at hU
  rw [htriple_eq, h123, hp13, hp23] at hI
  linarith

end

end awesome_exams.ma212.final.y2020_spring.p2_4
