module

public import awesome_exams.ma103.midterm.y2025_spring.p1_2.statement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_2

public section

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨{
      carrier := V3set
      zero_mem' := by simp [V3set]
      add_mem' := by
        intro a b ha hb
        simp only [V3set, Set.mem_ofPred_eq, Pi.add_apply] at *
        linarith
      smul_mem' := by
        intro c a ha
        simp only [V3set, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
        linear_combination c * ha }, rfl⟩
  · rintro ⟨W, hW⟩
    have h0 : (0 : Fin 3 → ℝ) ∈ V1set := by
      rw [← hW]
      exact W.zero_mem
    norm_num [V1set] at h0
  · rintro ⟨W, hW⟩
    have hu : (![1, 0, 1] : Fin 3 → ℝ) ∈ V2set := by norm_num [V2set]
    have hv : (![0, 1, 1] : Fin 3 → ℝ) ∈ V2set := by norm_num [V2set]
    have huW : (![1, 0, 1] : Fin 3 → ℝ) ∈ (↑W : Set (Fin 3 → ℝ)) := by
      rw [hW]; exact hu
    have hvW : (![0, 1, 1] : Fin 3 → ℝ) ∈ (↑W : Set (Fin 3 → ℝ)) := by
      rw [hW]; exact hv
    have hadd : (![1, 0, 1] : Fin 3 → ℝ) + ![0, 1, 1] ∈ (↑W : Set (Fin 3 → ℝ)) :=
      W.add_mem huW hvW
    rw [hW] at hadd
    norm_num [V2set] at hadd
  · rintro ⟨W, hW⟩
    have hx : (![1, 1, 0] : Fin 3 → ℝ) ∈ V4set := by norm_num [V4set]
    have hxW : (![1, 1, 0] : Fin 3 → ℝ) ∈ (↑W : Set (Fin 3 → ℝ)) := by
      rw [hW]; exact hx
    have hsmul : (-1 : ℝ) • (![1, 1, 0] : Fin 3 → ℝ) ∈ (↑W : Set (Fin 3 → ℝ)) :=
      W.smul_mem (-1) hxW
    rw [hW] at hsmul
    norm_num [V4set] at hsmul

end

end awesome_exams.ma103.midterm.y2025_spring.p1_2
