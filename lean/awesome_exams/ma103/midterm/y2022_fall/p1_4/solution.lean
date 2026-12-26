module

public import awesome_exams.ma103.midterm.y2022_fall.p1_4.statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_4

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  constructor
  · let S : Submodule ℝ (Fin 4 → ℝ) :=
      { carrier := Vset 1 (-2)
        zero_mem' := by simp [Vset]; norm_num
        add_mem' := by
          intro x y hx hy
          simp only [Vset, Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢
          norm_num at hx hy ⊢
          constructor <;> linarith
        smul_mem' := by
          intro c x hx
          simp only [Vset, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
          norm_num at hx ⊢
          refine ⟨?_, ?_⟩
          · linear_combination c * hx.1
          · linear_combination c * hx.2 }
    exact ⟨S, rfl⟩
  · intro a b hW
    obtain ⟨W, hW⟩ := hW
    have h0 : (0 : Fin 4 → ℝ) ∈ Vset a b := by
      rw [← hW]
      exact W.zero_mem
    simp only [Vset, Set.mem_ofPred_eq, Pi.zero_apply, add_zero, sub_zero, mul_zero] at h0
    constructor <;> linarith

end

end awesome_exams.ma103.midterm.y2022_fall.p1_4
