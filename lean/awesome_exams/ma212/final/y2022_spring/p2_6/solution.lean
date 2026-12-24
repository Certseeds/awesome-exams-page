module

public import awesome_exams.ma212.final.y2022_spring.p2_6.statement
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p2_6

open MeasureTheory ProbabilityTheory
open scoped unitInterval

public section

private lemma mean26_eq (n : ℕ) (p : I) : mean26 n p = (p : ℝ) * n := by
  unfold mean26
  have hLaw : HasLaw (fun k : ℕ => (k : ℝ)) (Bin(ℝ, n, p)) (binomial n p) :=
    ⟨by fun_prop, rfl⟩
  simpa using integral_of_hasLaw_binomial (X := fun k : ℕ => (k : ℝ))
    (P := binomial n p) hLaw

private lemma integrable_exp_binom (n : ℕ) (p : I) (t : ℝ) :
    Integrable (fun k : ℕ => Real.exp (t * (k : ℝ))) (binomial n p) :=
  integrable_binomial _

private lemma mgf_binomial (n : ℕ) (p : I) :
    mgf (fun k : ℕ => (k : ℝ)) (binomial n p)
      = fun t : ℝ => (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by
  funext t
  unfold mgf
  rw [integral_binomial]
  rw [← n.range_succ_eq_Iic]
  calc ∑ k ∈ Finset.range (n + 1),
        (↑(n.choose k) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) • Real.exp (t * (k : ℝ))
      = ∑ k ∈ Finset.range (n + 1),
          ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, mul_pow]
        have hexp : Real.exp (t * (k : ℝ)) = Real.exp t ^ k := by
          rw [mul_comm, ← Real.exp_nat_mul]
        rw [hexp]
        ring
    _ = ((p : ℝ) * Real.exp t + (1 - (p : ℝ))) ^ n := by
        rw [add_pow]
    _ = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by ring

private lemma iteratedDeriv_two_binom (n : ℕ) (p : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (1 - p + p * Real.exp t) ^ n) 0
      = (n : ℝ) * p * (1 - p) + ((n : ℝ) * p) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hbase_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun t : ℝ => 1 - p + p * Real.exp t) t := by
    intro t; fun_prop
  have hd1 : ∀ t : ℝ, deriv (fun t : ℝ => (1 - p + p * Real.exp t) ^ n) t
      = (n : ℝ) * ((1 - p + p * Real.exp t) ^ (n - 1)) * (p * Real.exp t) := by
    intro t
    rw [deriv_fun_pow (hbase_diff t) n]
    have hb : deriv (fun t : ℝ => 1 - p + p * Real.exp t) t = p * Real.exp t := by
      have h1 : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul p
      have h2 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp t) t := by
        simpa using h1.const_add (1 - p)
      exact h2.deriv
    rw [hb]
  have hfun : deriv (fun t : ℝ => (1 - p + p * Real.exp t) ^ n)
      = fun t : ℝ => (n : ℝ) * ((1 - p + p * Real.exp t) ^ (n - 1)) * (p * Real.exp t) :=
    funext hd1
  rw [hfun]
  have hdiff_base : DifferentiableAt ℝ (fun t : ℝ => (1 - p + p * Real.exp t) ^ (n - 1)) 0 := by
    apply DifferentiableAt.fun_pow
    fun_prop
  have hdiff_exp : DifferentiableAt ℝ (fun t : ℝ => p * Real.exp t) 0 := by fun_prop
  have hdiff_prod : DifferentiableAt ℝ
      (fun t : ℝ => ((1 - p + p * Real.exp t) ^ (n - 1)) * (p * Real.exp t)) 0 :=
    hdiff_base.mul hdiff_exp
  rw [show (fun t : ℝ => (n : ℝ) * ((1 - p + p * Real.exp t) ^ (n - 1)) * (p * Real.exp t))
      = fun t : ℝ => (n : ℝ) * (((1 - p + p * Real.exp t) ^ (n - 1)) * (p * Real.exp t)) by
        funext t; ring]
  rw [deriv_const_mul _ hdiff_prod]
  rw [deriv_fun_mul hdiff_base hdiff_exp]
  have hbd : deriv (fun t : ℝ => (1 - p + p * Real.exp t) ^ (n - 1)) 0
      = ((n - 1 : ℕ) : ℝ) * (1 - p + p * Real.exp 0) ^ ((n - 1) - 1) * (p * Real.exp 0) := by
    rw [deriv_fun_pow (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => 1 - p + p * Real.exp t) 0)]
    have hb : deriv (fun t : ℝ => 1 - p + p * Real.exp t) 0 = p * Real.exp 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp 0) 0 :=
        (Real.hasDerivAt_exp 0).const_mul p
      have h2 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp 0) 0 := by
        simpa using h1.const_add (1 - p)
      exact h2.deriv
    rw [hb]
  have hed : deriv (fun t : ℝ => p * Real.exp t) 0 = p * Real.exp 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp 0) 0 :=
      (Real.hasDerivAt_exp 0).const_mul p
    exact h1.deriv
  rw [hbd, hed]
  rcases n with _ | _ | m
  · simp
  · simp only [Real.exp_zero, one_mul, one_pow]
    ring
  · have hsub : ((m + 2 - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]; push_cast; ring
    simp only [Real.exp_zero, mul_one, hsub]
    norm_num [Nat.cast_add, Nat.cast_ofNat]
    ring

private lemma integrableExpSet_binom (n : ℕ) (p : I) :
    integrableExpSet (fun k : ℕ => (k : ℝ)) (binomial n p) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact integrable_exp_binom n p t

private lemma second_moment_binom (n : ℕ) (p : I) :
    ∫ k : ℕ, ((k : ℝ) ^ 2) ∂(binomial n p)
      = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + ((n : ℝ) * (p : ℝ)) ^ 2 := by
  let X : ℕ → ℝ := fun k => (k : ℝ)
  let μ : Measure ℕ := binomial n p
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [show integrableExpSet X μ = Set.univ from integrableExpSet_binom n p]
    simp
  have hmoment := iteratedDeriv_mgf_zero (X := X) (μ := μ) hmem 2
  have hmgf : mgf X μ = fun t : ℝ => (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n :=
    mgf_binomial n p
  rw [hmgf, iteratedDeriv_two_binom] at hmoment
  simpa [X, μ] using hmoment.symm

private lemma variance26_eq (n : ℕ) (p : I) :
    variance26 n p = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let X : ℕ → ℝ := fun k => (k : ℝ)
  let μ : Measure ℕ := binomial n p
  have hmemLp : MemLp X 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa [X, μ] using integrable_binomial (fun k : ℕ => ((k : ℝ) ^ 2))
  have hvar_eq : variance26 n p = Var[X; μ] := by
    unfold variance26 mean26
    simpa [X, μ] using (variance_eq_integral (X := X) (μ := μ) (by fun_prop)).symm
  rw [hvar_eq, variance_eq_sub hmemLp]
  have hint2 : ∫ x : ℕ, (X ^ 2) x ∂μ = ∫ k : ℕ, ((k : ℝ) ^ 2) ∂(binomial n p) := rfl
  have hint1 : ∫ x : ℕ, X x ∂μ = mean26 n p := rfl
  rw [hint2, hint1, second_moment_binom n p, mean26_eq n p]
  ring

theorem p2_6 : p2_6_stmt := by
  intro n p hmean hvar
  rw [mean26_eq] at hmean
  rw [variance26_eq] at hvar
  have hp : (p : ℝ) = 2 / 5 := by
    have hvar' : (12 / 5 : ℝ) * (1 - (p : ℝ)) = 36 / 25 := by
      calc (12 / 5 : ℝ) * (1 - (p : ℝ))
          = ((p : ℝ) * (n : ℝ)) * (1 - (p : ℝ)) := by rw [hmean]
        _ = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by ring
        _ = 36 / 25 := hvar
    linarith
  have hnR : (n : ℝ) = 6 := by
    rw [hp] at hmean
    linarith
  exact ⟨by exact_mod_cast hnR, hp⟩

end

end awesome_exams.ma212.final.y2022_spring.p2_6
