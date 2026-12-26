module

public import awesome_exams.ma127.midterm.y2025_spring.p6.statement
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p6

@[expose] public section

open Filter
open scoped Topology

private lemma seq6_eq (n : ℕ) : seq6 n = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [seq6]
  | succ n ih =>
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [seq6, ih]
    push_cast
    field_simp [h1, h2]
    ring

theorem p6_1 : p6_1_stmt := by
  constructor
  · intro n
    rw [seq6_eq (n + 1), seq6_eq n]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    nlinarith
  · intro n
    rw [seq6_eq n]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [le_div_iff₀ h1]
    nlinarith

theorem p6_2 : p6_2_stmt := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have heq : (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) =ᶠ[atTop]
        (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      filter_upwards with n
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1]
      ring
    simpa using Filter.Tendsto.congr' heq h1
  refine Filter.Tendsto.congr' ?_ h
  exact Filter.Eventually.of_forall fun n => (seq6_eq n).symm

end

end awesome_exams.ma127.midterm.y2025_spring.p6
