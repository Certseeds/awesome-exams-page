module

public import awesome_exams.ma127.midterm.y2023_spring.p2_5.statement
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_5

@[expose] public section

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt
  let u : ℝ := -Real.log 2
  have h_exp : HasSum (fun n : ℕ => u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
    have h := NormedSpace.expSeries_div_hasSum_exp u
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  have hexpu : Real.exp u = 1 / 2 := by
    dsimp [u]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have htail : HasSum
      (fun n : ℕ => u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) (1 / 2 - 1) := by
    have h :=
      (hasSum_nat_add_iff' (f := fun n : ℕ => u ^ n / (Nat.factorial n : ℝ)) 1).mpr h_exp
    simpa [hexpu] using h
  have hterm : (fun n : ℕ =>
        (-1 : ℝ) ^ (n + 1) * (Real.log 2) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ)) =
      fun n : ℕ => u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    funext n
    dsimp [u]
    rw [show (-Real.log 2 : ℝ) = (-1 : ℝ) * Real.log 2 by ring, mul_pow]
  rw [hterm]
  convert htail using 1
  norm_num

end

end awesome_exams.ma127.midterm.y2023_spring.p2_5
