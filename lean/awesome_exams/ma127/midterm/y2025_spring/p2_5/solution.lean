module

public import awesome_exams.ma127.midterm.y2025_spring.p2_5.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_5

@[expose] public section

open Filter
open scoped Topology

theorem p2_5 : p2_5_stmt := by
  let B : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n / (Nat.factorial n : ℝ)
  have hB : HasSum B (Real.exp (1 / 2)) := by
    simpa [B, ← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
  have hB1 : HasSum (fun n : ℕ => B (n + 1)) (Real.exp (1 / 2) - 1) := by
    have h := (hasSum_nat_add_iff' (f := B) (g := Real.exp (1 / 2)) 1).mpr hB
    have hB0 : B 0 = 1 := by norm_num [B, Nat.factorial]
    simpa [hB0] using h
  have hB2 : HasSum (fun n : ℕ => B (n + 2)) (Real.exp (1 / 2) - 3 / 2) := by
    have h := (hasSum_nat_add_iff' (f := B) (g := Real.exp (1 / 2)) 2).mpr hB
    have hs : (∑ i ∈ Finset.range 2, B i) = 3 / 2 := by norm_num [B, Nat.factorial]
    simpa [hs] using h
  have h2 : HasSum (fun n : ℕ => 2 * B (n + 2)) (2 * (Real.exp (1 / 2) - 3 / 2)) :=
    HasSum.mul_left 2 hB2
  have hcomb : HasSum (fun n : ℕ => B (n + 1) - 2 * B (n + 2))
      ((Real.exp (1 / 2) - 1) - 2 * (Real.exp (1 / 2) - 3 / 2)) :=
    hB1.sub h2
  have hlim : (Real.exp (1 / 2) - 1) - 2 * (Real.exp (1 / 2) - 3 / 2) = 2 - Real.exp (1 / 2) := by
    ring
  rw [hlim] at hcomb
  refine hcomb.congr_fun ?_
  intro n
  have hfac : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  simp only [B]
  rw [hfac]
  have hfact1 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
  have hfact2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [hfact1, hfact2, h2pow]
  have hp1 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hp2 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2) ^ (n + 1) * (1 / 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  rw [hp2]
  calc ((n + 1 : ℕ) : ℝ)
      = ((n + 2 : ℕ) : ℝ) * (2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) -
          2 * (2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2) := by
            rw [hp1]
            push_cast
            ring
    _ = 2 ^ (n + 1) * (((n + 2 : ℕ) : ℝ) * (1 / 2) ^ (n + 1) -
          2 * ((1 / 2) ^ (n + 1) * (1 / 2))) := by
          ring

end

end awesome_exams.ma127.midterm.y2025_spring.p2_5
