module

public import awesome_exams.ma103.midterm.y2022_fall.p2_5.statement
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_5

open scoped Matrix

@[expose] public section

theorem p2_5 : p2_5_stmt := by
  intro m n A b eta1 eta2 lam1 lam2 hb h1 h2 h3
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2] at h3
  rw [← add_smul] at h3
  have h4 : (lam1 + lam2 - 1) • b = 0 := by
    rw [sub_smul, sub_eq_zero]
    rwa [one_smul]
  have h5 : lam1 + lam2 - 1 = 0 := by
    rcases smul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h hb
  linarith

end

end awesome_exams.ma103.midterm.y2022_fall.p2_5
