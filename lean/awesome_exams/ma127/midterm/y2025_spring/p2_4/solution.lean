module

public import awesome_exams.ma127.midterm.y2025_spring.p2_4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.NormNum.NatFactorial

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_4

@[expose] public section

open Filter
open scoped Topology

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  have heq : (fun x : ℝ => (x - 1) / (4 - x)) =ᶠ[𝓝 (0 : ℝ)]
      (fun x : ℝ => (-1 : ℝ) + 3 * (1 / (4 - x))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 4)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hxlt : x < 4 := lt_of_le_of_lt (le_abs_self x) hx
    have h4 : 4 - x ≠ 0 := by linarith
    field_simp [h4]
    ring
  rw [Filter.EventuallyEq.iteratedDeriv_eq 10 heq]
  rw [iteratedDeriv_const_add (n := 10) (by norm_num) (-1 : ℝ)]
  rw [iteratedDeriv_const_mul_field (n := 10) (3 : ℝ) (fun z : ℝ => 1 / (4 - z))]
  have hcomp := iteratedDeriv_comp_const_sub (n := 10) (f := fun y : ℝ => 1 / y) (s := (4 : ℝ))
  rw [show (fun z : ℝ => 1 / (4 - z)) = (fun z : ℝ => (fun y : ℝ => 1 / y) (4 - z)) from rfl]
  rw [hcomp]
  simp only [smul_eq_mul]
  have hbase := iteratedDerivWithin_one_div (𝕜 := ℝ) (s := Set.univ) 10 isOpen_univ
  have hval : iteratedDeriv 10 (fun y : ℝ => 1 / y) (4 - 0) =
      (-1 : ℝ) ^ 10 * (Nat.factorial 10 : ℝ) * (4 - 0) ^ ((-1 : ℤ) - 10) := by
    have hx : (4 - 0 : ℝ) ∈ (Set.univ : Set ℝ) := trivial
    have h := hbase hx
    simpa [iteratedDerivWithin_univ] using h
  rw [hval]
  norm_num

end

end awesome_exams.ma127.midterm.y2025_spring.p2_4
