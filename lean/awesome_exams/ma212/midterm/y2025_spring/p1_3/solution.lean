module

public import awesome_exams.ma212.midterm.y2025_spring.p1_3.statement
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Aesop.Main

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_3

open MeasureTheory

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro Ω _ P _ D T h
  rcases h with ⟨hDm, hTm, hPD, hcondD, hcondDc⟩
  have hDne : P.real D ≠ 0 := by
    rw [hPD]
    norm_num
  have hDcval : P.real Dᶜ = 999 / 1000 := by
    have h := measureReal_compl (μ := P) (s := D) hDm
    rw [probReal_univ, hPD] at h
    linarith
  have hTD : P.real (T ∩ D) = 98 / 100000 := by
    unfold condProb13 at hcondD
    rw [hPD] at hcondD
    field_simp [hDne] at hcondD
    linarith
  have hTDc : P.real (T ∩ Dᶜ) = 999 / 100000 := by
    unfold condProb13 at hcondDc
    rw [hDcval] at hcondDc
    have hDcne : P.real Dᶜ ≠ 0 := by
      rw [hDcval]
      norm_num
    field_simp [hDcne] at hcondDc
    linarith
  have hdij : Disjoint (T ∩ D) (T ∩ Dᶜ) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hunion : (T ∩ D) ∪ (T ∩ Dᶜ) = T := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hPT : P.real T = 1097 / 100000 := by
    have h := measureReal_union (μ := P) (s₁ := T ∩ D) (s₂ := T ∩ Dᶜ) hdij
      (hTm.inter hDm.compl)
    rw [hunion, hTD, hTDc] at h
    linarith
  unfold condProb13
  rw [Set.inter_comm, hTD, hPT]
  norm_num

end

end awesome_exams.ma212.midterm.y2025_spring.p1_3
