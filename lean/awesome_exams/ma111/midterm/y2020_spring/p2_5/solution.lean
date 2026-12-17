module

public import awesome_exams.ma111.midterm.y2020_spring.p2_5.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

set_option linter.style.header false
set_option linter.dupNamespace false

universe u

namespace awesome_exams.ma111.midterm.y2020_spring.p2_5

public section

theorem p2_5 : p2_5_stmt.{u} := by
  intro h
  let V := ULift.{u, 0} (Fin 2 → ℂ)
  have hfin : Module.finrank ℂ V = 2 := by
    rw [finrank_ulift, Module.finrank_fin_fun]
  have hker : LinearMap.ker ((0 : Module.End ℂ V) ^ (2 - 1)) =
      LinearMap.ker ((0 : Module.End ℂ V) ^ 2) := by simp
  have hnot : ¬ IsInvertible (0 : Module.End ℂ V) := by
    unfold IsInvertible
    rw [LinearMap.isUnit_iff_ker_eq_bot]
    simp
  exact hnot (h V 2 (by norm_num) hfin 0 hker)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_5
