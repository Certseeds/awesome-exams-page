module

public import awesome_exams.ma103.midterm.y2022_fall.p1_3.statement
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_3

@[expose] public section

set_option maxHeartbeats 800000 in
-- Linear combination identity normalization with `module` can exceed default heartbeats.
theorem p1_3 : p1_3_stmt := by
  intro m n A b1 b2 b3 hli hA
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  have h' : g 0 • (b1 + b2) + g 1 • (b2 + b3) + g 2 • (b3 + b1) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hs : ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 0 • b1 +
      ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 1 • b2 +
      ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 2 • b3 = 0 := by
    have hid : ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 0 • b1 +
      ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 1 • b2 +
      ![g 0 + g 2, g 0 + g 1, g 1 + g 2] 2 • b3 =
      g 0 • (b1 + b2) + g 1 • (b2 + b3) + g 2 • (b3 + b1) := by
        simp only [Matrix.cons_val]
        module
    rw [hid, h']
  have hsum : ∑ j, ![g 0 + g 2, g 0 + g 1, g 1 + g 2] j • ![b1, b2, b3] j = 0 := by
    simpa [Fin.sum_univ_three] using hs
  have h0 := hli _ hsum 0
  have h1 := hli _ hsum 1
  have h2 := hli _ hsum 2
  simp [Matrix.cons_val] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

end

end awesome_exams.ma103.midterm.y2022_fall.p1_3
