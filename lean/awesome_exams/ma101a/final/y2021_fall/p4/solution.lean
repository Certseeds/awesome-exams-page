module

public import awesome_exams.ma101a.final.y2021_fall.p4.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p4

open Filter
open scoped Topology

public section

private lemma hasDerivAt_f4 (x : ℝ) (hx : 0 < x) :
    HasDerivAt f4
      (Real.rpow (x ^ 2 + 1) (Real.log x) *
        (2 * x * Real.log x / (x ^ 2 + 1) + Real.log (x ^ 2 + 1) / x)) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hbase : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    convert hsq.add_const (1 : ℝ) using 1
  have hexp : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have h := hbase.rpow hexp hpos
  unfold f4
  convert h using 1
  have hrpow_eq_pow : ∀ a b : ℝ, Real.rpow a b = a ^ b := fun a b => rfl
  simp_rw [hrpow_eq_pow]
  have hpow : (x ^ 2 + 1) ^ (Real.log x - 1) =
      (x ^ 2 + 1) ^ (Real.log x) / (x ^ 2 + 1) := by
    rw [Real.rpow_sub hpos (Real.log x) 1, Real.rpow_one]
  rw [hpow]
  field_simp [hx.ne', hpos.ne']

private lemma hasDerivAt_g4 (x : ℝ) :
    HasDerivAt g4 (2 * x * Real.cos (x ^ 2)) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have h := (Real.hasDerivAt_sin (x ^ 2)).comp x hsq
  unfold g4
  convert h using 1
  · ext t
    simp
  · ring

private lemma hasDerivAt_g4' (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t * Real.cos (t ^ 2))
      (2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)) x := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    convert (hasDerivAt_id' x).const_mul (2 : ℝ) using 1
    ring
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t ^ 2))
      (-Real.sin (x ^ 2) * (2 * x)) x := by
    have h := (Real.hasDerivAt_cos (x ^ 2)).comp x hsq
    convert h using 1
    ext t
    simp
  have h := hlin.mul hcos
  convert h using 1
  ring

private lemma iteratedDeriv_one_g4 :
    iteratedDeriv 1 g4 = fun x : ℝ => 2 * x * Real.cos (x ^ 2) := by
  funext x
  rw [iteratedDeriv_one]
  exact (hasDerivAt_g4 x).deriv

private lemma iteratedDeriv_two_g4 :
    iteratedDeriv 2 g4 =
      fun x : ℝ => 2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2) := by
  funext x
  rw [iteratedDeriv_succ (n := 1) (f := g4), iteratedDeriv_one_g4]
  exact (hasDerivAt_g4' x).deriv

private lemma iteratedDeriv_one_g4_apply (x : ℝ) :
    iteratedDeriv 1 g4 x = 2 * x * Real.cos (x ^ 2) := by
  rw [iteratedDeriv_one_g4]

private lemma iteratedDeriv_two_g4_apply (x : ℝ) :
    iteratedDeriv 2 g4 x = 2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2) := by
  rw [iteratedDeriv_two_g4]

private lemma ode_fun :
    (fun t : ℝ => t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t + 4 * t ^ 3 * g4 t) = 0 := by
  funext t
  rw [iteratedDeriv_two_g4_apply, iteratedDeriv_one_g4_apply]
  unfold g4
  change t * (2 * Real.cos (t ^ 2) - 4 * t ^ 2 * Real.sin (t ^ 2)) -
    2 * t * Real.cos (t ^ 2) + 4 * t ^ 3 * Real.sin (t ^ 2) = 0
  ring

private lemma choose3_cast (n : ℕ) :
    (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rcases lt_trichotomy n 3 with hlt | rfl | hge
  · interval_cases n <;> norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have h1 : n.descFactorial 3 = 6 * n.choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      norm_num
    have h2 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp [Nat.descFactorial, Nat.mul_assoc, Nat.mul_comm]
    have e1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      simpa using h
    have e2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have h := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ n)
      simpa using h
    have h3 : (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rw [h2, Nat.cast_mul, Nat.cast_mul, e1, e2]
    have h4 : (n.descFactorial 3 : ℝ) = 6 * (n.choose 3 : ℝ) := by
      rw [h1]
      push_cast
      ring
    rw [show (n.choose 3 : ℝ) * 6 = 6 * (n.choose 3 : ℝ) by ring, ← h4, h3]

private lemma iteratedDeriv_mul_id_zero (g : ℝ → ℝ) (n : ℕ)
    (hg : ContDiffAt ℝ (n : ℕ∞) g 0) :
    iteratedDeriv n (fun t : ℝ => t * g t) 0 = (n : ℝ) * iteratedDeriv (n - 1) g 0 := by
  have hf : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => t) 0 := by fun_prop
  have h := iteratedDeriv_mul (𝕜 := ℝ) (𝔸 := ℝ) (f := fun t : ℝ => t) (g := g) hf hg
  have hfun : (fun t : ℝ => t) * g = fun t : ℝ => t * g t := by
    funext t; rfl
  rw [hfun] at h
  rcases n with _ | m
  · simp at h ⊢
  · rw [h]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro b hb hb1
      simp [iteratedDeriv_fun_id_zero, hb1]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_range]
      omega

private lemma iteratedDeriv_mul_cube_zero (g : ℝ → ℝ) (n : ℕ)
    (hg : ContDiffAt ℝ (n : ℕ∞) g 0) :
    iteratedDeriv n (fun t : ℝ => t ^ 3 * g t) 0 =
      if 3 ≤ n then
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * iteratedDeriv (n - 3) g 0
      else 0 := by
  have hf : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => t ^ 3) 0 := by fun_prop
  have h := iteratedDeriv_mul (𝕜 := ℝ) (𝔸 := ℝ) (f := fun t : ℝ => t ^ 3) (g := g) hf hg
  have hfun : (fun t : ℝ => t ^ 3) * g = fun t : ℝ => t ^ 3 * g t := by
    funext t; rfl
  rw [hfun] at h
  by_cases h3 : 3 ≤ n
  · rw [ite_eq_left h3, h]
    rw [Finset.sum_eq_single_of_mem 3 (s := Finset.range (n + 1)) (f := fun i : ℕ =>
      ↑(n.choose i) * iteratedDeriv i (fun t : ℝ => t ^ 3) 0 *
        iteratedDeriv (n - i) g 0) (by simp; omega)]
    · have hpow3 : iteratedDeriv 3 (fun t : ℝ => t ^ 3) 0 = 6 := by
        rw [iteratedDeriv_fun_pow_zero]
        norm_num
      rw [hpow3, choose3_cast]
    · intro b hb hb3
      have hpow0 : iteratedDeriv b (fun t : ℝ => t ^ 3) 0 = 0 := by
        rw [iteratedDeriv_fun_pow_zero]
        simp [hb3]
      rw [hpow0]
      ring
  · rw [ite_eq_right h3]
    have hsum0 : (∑ i ∈ Finset.range (n + 1),
        ↑(n.choose i) * iteratedDeriv i (fun t : ℝ => t ^ 3) 0 *
          iteratedDeriv (n - i) g 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_ne : i ≠ 3 := by omega
      have hpow0 : iteratedDeriv i (fun t : ℝ => t ^ 3) 0 = 0 := by
        rw [iteratedDeriv_fun_pow_zero]
        simp [hi_ne]
      rw [hpow0]
      ring
    rw [h, hsum0]

private lemma iteratedDeriv_add_eq (f : ℝ → ℝ) (a b : ℕ) :
    iteratedDeriv (a + b) f = iteratedDeriv a (iteratedDeriv b f) := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  rw [Function.iterate_add_apply]

private lemma iteratedDeriv_ode_eq_zero (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => t * iteratedDeriv 2 g4 t) 0 -
      iteratedDeriv n (fun t : ℝ => iteratedDeriv 1 g4 t) 0 +
      4 * iteratedDeriv n (fun t : ℝ => t ^ 3 * g4 t) 0 = 0 := by
  have hcontA : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => t * iteratedDeriv 2 g4 t) 0 := by
    have hfun : (fun t : ℝ => t * iteratedDeriv 2 g4 t) =
        fun t : ℝ => t * (2 * Real.cos (t ^ 2) - 4 * t ^ 2 * Real.sin (t ^ 2)) := by
      funext t
      rw [iteratedDeriv_two_g4_apply]
    rw [hfun]
    fun_prop
  have hcontB : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => iteratedDeriv 1 g4 t) 0 := by
    have hfun : (fun t : ℝ => iteratedDeriv 1 g4 t) =
        fun t : ℝ => 2 * t * Real.cos (t ^ 2) := by
      funext t
      rw [iteratedDeriv_one_g4_apply]
    rw [hfun]
    fun_prop
  have hcontC : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => 4 * (t ^ 3 * g4 t)) 0 := by
    unfold g4
    fun_prop
  have hode : (fun t : ℝ => (t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t) +
      4 * (t ^ 3 * g4 t)) = 0 := by
    funext t
    have h := congrFun ode_fun t
    simp only [Pi.zero_apply] at h
    calc t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t + 4 * (t ^ 3 * g4 t)
        = t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t + 4 * t ^ 3 * g4 t := by ring
      _ = 0 := h
  have hlin_add := iteratedDeriv_fun_add
    (f := fun t : ℝ => t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t)
    (g := fun t : ℝ => 4 * (t ^ 3 * g4 t)) (x := 0) (n := n)
    (hcontA.sub hcontB) hcontC
  have hlin_sub := iteratedDeriv_fun_sub
    (f := fun t : ℝ => t * iteratedDeriv 2 g4 t)
    (g := fun t : ℝ => iteratedDeriv 1 g4 t) (x := 0) (n := n) hcontA hcontB
  have hzero : iteratedDeriv n (fun t : ℝ =>
      (t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t) + 4 * (t ^ 3 * g4 t)) 0 = 0 := by
    rw [hode]
    simp
  have h1 : iteratedDeriv n
      (fun t : ℝ => t * iteratedDeriv 2 g4 t - iteratedDeriv 1 g4 t) 0 +
      iteratedDeriv n (fun t : ℝ => 4 * (t ^ 3 * g4 t)) 0 = 0 := by
    rw [← hlin_add]
    exact hzero
  have hC : iteratedDeriv n (fun t : ℝ => 4 * (t ^ 3 * g4 t)) 0 =
      4 * iteratedDeriv n (fun t : ℝ => t ^ 3 * g4 t) 0 := by
    exact (iteratedDeriv_const_mul_field (n := n) (x := (0 : ℝ)) (4 : ℝ)
      (fun t : ℝ => t ^ 3 * g4 t))
  rw [hlin_sub, hC] at h1
  exact h1

private lemma iteratedDeriv_g4_rec (n : ℕ) (hn : 3 ≤ n) :
    iteratedDeriv (n + 1) g4 0 =
      -4 * (n : ℝ) * ((n : ℝ) - 2) * iteratedDeriv (n - 3) g4 0 := by
  have hcont2 : ContDiffAt ℝ (n : ℕ∞) (fun t : ℝ => iteratedDeriv 2 g4 t) 0 := by
    have hfun : (fun t : ℝ => iteratedDeriv 2 g4 t) =
        fun t : ℝ => 2 * Real.cos (t ^ 2) - 4 * t ^ 2 * Real.sin (t ^ 2) := by
      funext t
      rw [iteratedDeriv_two_g4_apply]
    rw [hfun]
    fun_prop
  have hcontY : ContDiffAt ℝ (n : ℕ∞) g4 0 := by
    unfold g4
    fun_prop
  have hA := iteratedDeriv_mul_id_zero
    (g := fun t : ℝ => iteratedDeriv 2 g4 t) n hcont2
  have hAeq : iteratedDeriv (n - 1) (fun t : ℝ => iteratedDeriv 2 g4 t) 0 =
      iteratedDeriv (n + 1) g4 0 := by
    have h := congrFun (iteratedDeriv_add_eq g4 (n - 1) 2) 0
    have hidx : (n - 1) + 2 = n + 1 := by omega
    rw [hidx] at h
    exact h.symm
  have hBeq : iteratedDeriv n (fun t : ℝ => iteratedDeriv 1 g4 t) 0 =
      iteratedDeriv (n + 1) g4 0 := by
    have h := congrFun (iteratedDeriv_add_eq g4 n 1) 0
    exact h.symm
  have hC := iteratedDeriv_mul_cube_zero (g := g4) n hcontY
  have hC' : iteratedDeriv n (fun t : ℝ => t ^ 3 * g4 t) 0 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * iteratedDeriv (n - 3) g4 0 := by
    rw [hC, ite_eq_left hn]
  have hode := iteratedDeriv_ode_eq_zero n
  rw [hA, hAeq, hBeq, hC'] at hode
  have hcoef : (n : ℝ) - 1 ≠ 0 := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hX : ((n : ℝ) - 1) * iteratedDeriv (n + 1) g4 0 +
      4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        iteratedDeriv (n - 3) g4 0 = 0 := by
    linarith [hode]
  apply mul_left_cancel₀ hcoef
  calc ((n : ℝ) - 1) * iteratedDeriv (n + 1) g4 0
      = - (4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
          iteratedDeriv (n - 3) g4 0) := by linarith
    _ = ((n : ℝ) - 1) * (-4 * (n : ℝ) * ((n : ℝ) - 2) *
          iteratedDeriv (n - 3) g4 0) := by ring

private lemma even_step (k : ℕ) :
    -4 * ((4 * k + 5 : ℕ) : ℝ) * ((4 * k + 3 : ℕ) : ℝ) *
      ((-1 : ℝ) ^ k * ((Nat.factorial (4 * k + 2) : ℕ) : ℝ) /
        ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))
    = (-1 : ℝ) ^ (k + 1) * ((Nat.factorial (4 * (k + 1) + 2) : ℕ) : ℝ) /
        ((Nat.factorial (2 * (k + 1) + 1) : ℕ) : ℝ) := by
  have hidx1 : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
  have hidx2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [hidx1, hidx2]
  have hfac1N : Nat.factorial (4 * k + 6) =
      (4 * k + 6) * (4 * k + 5) * (4 * k + 4) * (4 * k + 3) *
        Nat.factorial (4 * k + 2) := by
    have e6 : 4 * k + 6 = (4 * k + 5) + 1 := by omega
    have e5 : 4 * k + 5 = (4 * k + 4) + 1 := by omega
    have e4 : 4 * k + 4 = (4 * k + 3) + 1 := by omega
    have e3 : 4 * k + 3 = (4 * k + 2) + 1 := by omega
    rw [e6, e5, e4, e3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  have hfac2N : Nat.factorial (2 * k + 3) =
      (2 * k + 3) * (2 * k + 2) * Nat.factorial (2 * k + 1) := by
    have e3 : 2 * k + 3 = (2 * k + 2) + 1 := by omega
    have e2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    rw [e3, e2, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac1 : ((Nat.factorial (4 * k + 6) : ℕ) : ℝ) =
      ((4 * k + 6 : ℕ) : ℝ) * ((4 * k + 5 : ℕ) : ℝ) * ((4 * k + 4 : ℕ) : ℝ) *
        ((4 * k + 3 : ℕ) : ℝ) * ((Nat.factorial (4 * k + 2) : ℕ) : ℝ) := by
    rw [hfac1N]
    push_cast
    ring
  have hfac2 : ((Nat.factorial (2 * k + 3) : ℕ) : ℝ) =
      ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) *
        ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
    rw [hfac2N]
    push_cast
    ring
  rw [hfac1, hfac2, pow_succ]
  have hpos1 : ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hpos2 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpos3 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos1, hpos2, hpos3]
  push_cast
  ring

private lemma iteratedDeriv_even_formula (k : ℕ) :
    iteratedDeriv (4 * k + 2) g4 0 =
      (-1 : ℝ) ^ k * ((Nat.factorial (4 * k + 2) : ℕ) : ℝ) /
        ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
  induction k with
  | zero =>
    have h2 : iteratedDeriv 2 g4 0 = 2 := by
      rw [iteratedDeriv_two_g4_apply]
      norm_num
    simpa using h2
  | succ k ih =>
    have hidx : 4 * (k + 1) + 2 = (4 * k + 5) + 1 := by ring
    rw [hidx, iteratedDeriv_g4_rec (4 * k + 5) (by omega)]
    have hidx2 : 4 * k + 5 - 3 = 4 * k + 2 := by omega
    rw [hidx2, ih]
    have hcast : (((4 * k + 5 : ℕ) : ℝ) - 2) = ((4 * k + 3 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    exact even_step k

theorem p4 : p4_stmt := by
  constructor
  · intro x hx
    exact hasDerivAt_f4 x hx
  · have h := iteratedDeriv_even_formula 12
    have hidx : 4 * 12 + 2 = 50 := by norm_num
    have hidx2 : 2 * 12 + 1 = 25 := by norm_num
    rw [hidx, hidx2] at h
    have hsign : (-1 : ℝ) ^ 12 = 1 := by norm_num
    rw [hsign, one_mul] at h
    exact h

end

end awesome_exams.ma101a.final.y2021_fall.p4
