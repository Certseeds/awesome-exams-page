module

public import awesome_exams.ma212.midterm.y2021_spring.p3_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_1

open MeasureTheory

@[expose] public section

theorem p3_1 : p3_1_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ A B p hAm hBm hp0 hp1 hBval hcond1 hcond2
    have hBne : P.real B ≠ 0 := by rw [hBval]; exact ne_of_gt hp0
    have hBA : P.real (B ∩ A) = p := by
      unfold condProbReal at hcond1
      have h := hcond1
      rw [hBval] at h
      field_simp [hBne] at h
      linarith
    have hBc_ne : P.real (Bᶜ) ≠ 0 := by
      rw [probReal_compl_eq_one_sub hBm, hBval]
      linarith
    have hBcA : P.real (Bᶜ ∩ A) = (1 - p) / 4 := by
      unfold condProbReal at hcond2
      rw [probReal_compl_eq_one_sub hBm, hBval] at hcond2
      field_simp [hBc_ne] at hcond2
      linarith
    have hdisj : Disjoint (B ∩ A) (Bᶜ ∩ A) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.1 hx1.1
    have hunion : (B ∩ A) ∪ (Bᶜ ∩ A) = A := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    have hAval : P.real A = p + (1 - p) / 4 := by
      have h := measureReal_union (μ := P) (s₁ := B ∩ A) (s₂ := Bᶜ ∩ A) hdisj
        (hBm.compl.inter hAm)
      rw [hunion, hBA, hBcA] at h
      exact h
    have hAB : P.real (A ∩ B) = p := by
      rw [Set.inter_comm, hBA]
    have hA_ne : P.real A ≠ 0 := by
      rw [hAval]
      have : 0 < p + (1 - p) / 4 := by linarith
      exact ne_of_gt this
    unfold condProbReal posterior31
    rw [hAB, hAval]
    field_simp [hA_ne]
    ring
  · unfold posterior31
    norm_num
  · unfold posterior31
    norm_num

end

end awesome_exams.ma212.midterm.y2021_spring.p3_1
