module

public import awesome_exams.ma212.midterm.y2020_unknown.p2_1.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_1

open MeasureTheory

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro Ω _ P _ A B hA hB hexact hsum
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have hAB_sub_A : A ∩ B ⊆ A := Set.inter_subset_left
  have hAB_sub_B : A ∩ B ⊆ B := Set.inter_subset_right
  have hAdiff : A \ (A ∩ B) = A ∩ Bᶜ := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_compl_iff]
  have hBdiff : B \ (A ∩ B) = Aᶜ ∩ B := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_compl_iff, and_comm]
  have hA_B : P.real (A ∩ Bᶜ) = P.real A - P.real (A ∩ B) := by
    rw [← hAdiff, measureReal_sdiff hAB_sub_A hAB]
  have hB_A : P.real (Aᶜ ∩ B) = P.real B - P.real (A ∩ B) := by
    rw [← hBdiff, measureReal_sdiff hAB_sub_B hAB]
  have hPAB : P.real (A ∩ B) = 1 / 10 := by
    unfold exactlyOneProb21 at hexact
    rw [hA_B, hB_A] at hexact
    linarith
  have hset : Aᶜ ∪ Bᶜ = (A ∩ B)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or]
  have hcompl : P.real (A ∩ B)ᶜ = 1 - P.real (A ∩ B) := by
    have h := measureReal_add_measureReal_compl (μ := P) (s := A ∩ B) hAB
    rw [probReal_univ] at h
    linarith
  unfold atLeastOneNotProb21
  rw [hset, hcompl, hPAB]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_1
