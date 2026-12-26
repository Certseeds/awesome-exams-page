module

public import awesome_exams.ma103.midterm.y2025_spring.p6.statement
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p6

public section

private lemma S_diff_identity (c d : ℝ) :
    S c d - S (-51 / 70) (41 / 8) =
      (7 / 30 : ℝ) * (15 * (c - -51 / 70) + 4 * (d - 41 / 8)) ^ 2 +
        (4 / 15 : ℝ) * (d - 41 / 8) ^ 2 := by
  simp [S, vecX, vecY]
  ring

theorem p6 : p6_stmt := by
  intro c d
  constructor
  · intro hmin
    have h1 : S c d ≤ S (-51 / 70) (41 / 8) := hmin _ _
    have hid := S_diff_identity c d
    have hsq1 : 0 ≤ (7 / 30 : ℝ) * (15 * (c - -51 / 70) + 4 * (d - 41 / 8)) ^ 2 := by positivity
    have hsq2 : 0 ≤ (4 / 15 : ℝ) * (d - 41 / 8) ^ 2 := by positivity
    have hz1 : (7 / 30 : ℝ) * (15 * (c - -51 / 70) + 4 * (d - 41 / 8)) ^ 2 = 0 := by
      linarith
    have hz2 : (4 / 15 : ℝ) * (d - 41 / 8) ^ 2 = 0 := by
      linarith
    have hd_sq : (d - 41 / 8) ^ 2 = 0 := by linarith
    have hd : d - 41 / 8 = 0 := sq_eq_zero_iff.mp hd_sq
    simp only [hd, mul_zero, add_zero] at hz1
    have hc_sq : (15 * (c - -51 / 70)) ^ 2 = 0 := by linarith
    have hc15 : 15 * (c - -51 / 70) = 0 := sq_eq_zero_iff.mp hc_sq
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ c' d'
    have hid := S_diff_identity c' d'
    have hsq1 : 0 ≤ (7 / 30 : ℝ) * (15 * (c' - -51 / 70) + 4 * (d' - 41 / 8)) ^ 2 := by positivity
    have hsq2 : 0 ≤ (4 / 15 : ℝ) * (d' - 41 / 8) ^ 2 := by positivity
    linarith

end

end awesome_exams.ma103.midterm.y2025_spring.p6
