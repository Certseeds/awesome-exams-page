module

public import awesome_exams.ma103.final.y2023_fall.p2_4.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p2_4

public section

private lemma seq_closed_form (n : ℕ) :
    seq n = ((1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) /
      (2 * Real.sqrt 2) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha2 : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by
    nlinarith
  have hb2 : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
    nlinarith
  have hd : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one =>
    simp only [seq, pow_one]
    field_simp [hd]
    ring
  | more n ih_n ih_n1 =>
    have hstep : seq (n + 2) = 2 * seq (n + 1) + seq n := rfl
    have ha2n : (1 + Real.sqrt 2) ^ (n + 2) =
        2 * (1 + Real.sqrt 2) ^ (n + 1) + (1 + Real.sqrt 2) ^ n := by
      calc
        (1 + Real.sqrt 2) ^ (n + 2) =
            (1 + Real.sqrt 2) ^ n * (1 + Real.sqrt 2) ^ 2 := by rw [pow_add]
        _ = (1 + Real.sqrt 2) ^ n * (2 * (1 + Real.sqrt 2) + 1) := by rw [ha2]
        _ = 2 * (1 + Real.sqrt 2) ^ (n + 1) + (1 + Real.sqrt 2) ^ n := by
          rw [pow_succ]
          ring
    have hb2n : (1 - Real.sqrt 2) ^ (n + 2) =
        2 * (1 - Real.sqrt 2) ^ (n + 1) + (1 - Real.sqrt 2) ^ n := by
      calc
        (1 - Real.sqrt 2) ^ (n + 2) =
            (1 - Real.sqrt 2) ^ n * (1 - Real.sqrt 2) ^ 2 := by rw [pow_add]
        _ = (1 - Real.sqrt 2) ^ n * (2 * (1 - Real.sqrt 2) + 1) := by rw [hb2]
        _ = 2 * (1 - Real.sqrt 2) ^ (n + 1) + (1 - Real.sqrt 2) ^ n := by
          rw [pow_succ]
          ring
    rw [hstep, ih_n, ih_n1, ha2n, hb2n]
    field_simp [hd]
    ring

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  rw [seq_closed_form 100]
  ring

end

end awesome_exams.ma103.final.y2023_fall.p2_4
