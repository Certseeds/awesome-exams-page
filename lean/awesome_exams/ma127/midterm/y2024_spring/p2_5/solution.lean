module

public import awesome_exams.ma127.midterm.y2024_spring.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.NatFactorial

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_5

@[expose] public section

private lemma iteratedDeriv_inv_linear_five :
    iteratedDeriv 5 (fun x : ℝ => (1 + 2 * x)⁻¹) 0 = -32 * (Nat.factorial 5 : ℝ) := by
  have hfun : (fun x : ℝ => (1 + 2 * x)⁻¹) = fun x : ℝ => (2 * x + 1)⁻¹ := by
    funext x
    ring_nf
  rw [hfun, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv_linear (𝕜 := ℝ) 5 2 1
  -- h : deriv^[5] (fun x => (2 * x + 1)⁻¹) = fun x => (-1)^5 * 5! * 2^5 * (2*x+1)^(-1-5)
  rw [h]
  norm_num [Nat.factorial]

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt
  have hfg : (fun x : ℝ => x ^ 10 / (1 + 2 * x)) =
      (fun x : ℝ => x ^ 10) * (fun x : ℝ => (1 + 2 * x)⁻¹) := by
    funext x
    rw [Pi.mul_apply, div_eq_mul_inv]
  have hf : ContDiffAt ℝ (15 : ℕ) (fun x : ℝ => x ^ 10) 0 := by fun_prop
  have hg : ContDiffAt ℝ (15 : ℕ) (fun x : ℝ => (1 + 2 * x)⁻¹) 0 := by
    apply ContDiffAt.inv
    · fun_prop
    · norm_num
  have hmul := iteratedDeriv_mul (n := 15) (x := 0) (f := fun x : ℝ => x ^ 10)
    (g := fun x : ℝ => (1 + 2 * x)⁻¹) hf hg
  rw [hfg, hmul]
  have hsum :
      (∑ i ∈ Finset.range (15 + 1),
          Nat.choose 15 i * iteratedDeriv i (fun x : ℝ => x ^ 10) 0 *
            iteratedDeriv (15 - i) (fun x : ℝ => (1 + 2 * x)⁻¹) 0) =
        ((Nat.choose 15 10 : ℝ) * (Nat.factorial 10 : ℝ)) *
          iteratedDeriv 5 (fun x : ℝ => (1 + 2 * x)⁻¹) 0 := by
    rw [Finset.sum_eq_single 10]
    · have h10 : iteratedDeriv 10 (fun x : ℝ => x ^ 10) 0 = (Nat.factorial 10 : ℝ) := by
        change iteratedDeriv 10 (· ^ 10) (0 : ℝ) = _
        rw [iteratedDeriv_fun_pow_zero]
        simp
      rw [h10]
    · intro i hi hne
      have hzero : iteratedDeriv i (fun x : ℝ => x ^ 10) 0 = 0 := by
        change iteratedDeriv i (· ^ 10) (0 : ℝ) = 0
        rw [iteratedDeriv_fun_pow_zero]
        simp [hne]
      simp [hzero]
    · intro hnot
      exfalso
      apply hnot
      simp
  rw [hsum, iteratedDeriv_inv_linear_five]
  norm_num [Nat.choose, Nat.factorial]

end

end awesome_exams.ma127.midterm.y2024_spring.p2_5
