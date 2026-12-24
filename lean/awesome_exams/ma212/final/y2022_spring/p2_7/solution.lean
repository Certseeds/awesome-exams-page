module

public import awesome_exams.ma212.final.y2022_spring.p2_7.statement
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace awesome_exams.ma212.final.y2022_spring.p2_7

public section

private lemma poissonReal_eq_map (r : ℝ≥0) :
    Po(ℝ, r) = (Po(r)).map (Nat.cast : ℕ → ℝ) := rfl

private lemma measurable_exp_mul (t : ℝ) :
    Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop

private lemma poisson_integrable_exp (r : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (Po(ℝ, r)) := by
  rw [poissonReal_eq_map]
  rw [integrable_map_measure (measurable_exp_mul t).aestronglyMeasurable
    measurable_from_nat.aemeasurable]
  rw [integrable_poissonMeasure_iff]
  have hsum : Summable (fun n : ℕ =>
      Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp t)).summable.mul_left _
  refine hsum.congr fun n => ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (t * (n : ℝ)) = Real.exp t ^ n := by
    rw [mul_comm, ← Real.exp_nat_mul]
  rw [hexp]
  field_simp
  ring

private lemma poisson_mgf (r : ℝ≥0) (t : ℝ) :
    mgf id (Po(ℝ, r)) t = Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  unfold mgf
  change ∫ x : ℝ, Real.exp (t * x) ∂Po(ℝ, r) = Real.exp ((r : ℝ) * (Real.exp t - 1))
  rw [poissonReal_eq_map]
  rw [integral_map (φ := (Nat.cast : ℕ → ℝ))
    (μ := Po(r)) measurable_from_nat.aemeasurable
    (measurable_exp_mul t).aestronglyMeasurable]
  rw [integral_poissonMeasure]
  have hterm : ∀ n : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • Real.exp (t * (n : ℝ))
      = Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [smul_eq_mul, mul_pow]
    have hexp : Real.exp (t * (n : ℝ)) = Real.exp t ^ n := by
      rw [mul_comm, ← Real.exp_nat_mul]
    rw [hexp]
    field_simp
  calc ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) •
        Real.exp (t * (n : ℝ))
      = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ)) := by
        exact tsum_congr hterm
    _ = Real.exp (-(r : ℝ)) * ∑' n : ℕ, (((r : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ)) := by
        rw [tsum_mul_left]
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp t) := by
        rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp t)).tsum_eq]
        rw [← Real.exp_eq_exp_ℝ]
    _ = Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma iteratedDeriv_two_poissonMGF (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (a * (Real.exp t - 1))) 0 = a ^ 2 + a := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdiff1 : ∀ t : ℝ, DifferentiableAt ℝ (fun t : ℝ => Real.exp (a * (Real.exp t - 1))) t := by
    intro t; fun_prop
  have hd1 : ∀ t : ℝ, deriv (fun t : ℝ => Real.exp (a * (Real.exp t - 1))) t
      = Real.exp (a * (Real.exp t - 1)) * (a * Real.exp t) := by
    intro t
    rw [deriv_exp (f := fun t : ℝ => a * (Real.exp t - 1)) (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => a * (Real.exp t - 1)) t)]
    have h : deriv (fun t : ℝ => a * (Real.exp t - 1)) t = a * Real.exp t := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ => a * (Real.exp t - 1)) (a * Real.exp t) t :=
        h1.const_mul a
      exact h2.deriv
    rw [h]
  have hfun : deriv (fun t : ℝ => Real.exp (a * (Real.exp t - 1)))
      = fun t : ℝ => Real.exp (a * (Real.exp t - 1)) * (a * Real.exp t) := funext hd1
  rw [hfun]
  have hdiffA : DifferentiableAt ℝ (fun t : ℝ => Real.exp (a * (Real.exp t - 1))) 0 := by fun_prop
  have hdiffB : DifferentiableAt ℝ (fun t : ℝ => a * Real.exp t) 0 := by fun_prop
  rw [deriv_fun_mul hdiffA hdiffB]
  have hA0 : deriv (fun t : ℝ => Real.exp (a * (Real.exp t - 1))) 0 = a := by
    rw [hd1]
    simp [Real.exp_zero]
  have hB0 : deriv (fun t : ℝ => a * Real.exp t) 0 = a := by
    have h1 : HasDerivAt (fun t : ℝ => a * Real.exp t) (a * Real.exp 0) 0 :=
      (Real.hasDerivAt_exp 0).const_mul a
    simpa using h1.deriv
  rw [hA0, hB0]
  simp [Real.exp_zero]
  ring

private lemma poisson_second_moment (r : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂Po(ℝ, r) = (r : ℝ) ^ 2 + (r : ℝ) := by
  let μ : Measure ℝ := Po(ℝ, r)
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    have hset : integrableExpSet id μ = Set.univ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact poisson_integrable_exp r t
    rw [hset, interior_univ]
    simp
  have h := iteratedDeriv_mgf_zero (X := id) (μ := μ) hmem 2
  have hmgf : mgf id μ = fun t : ℝ => Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
    funext t
    exact poisson_mgf r t
  rw [hmgf, iteratedDeriv_two_poissonMGF] at h
  simpa [μ] using h.symm

theorem p2_7 : p2_7_stmt := by
  intro Ω _ P _ r X hX hind
  let s : Finset (Fin 3) := {0, 1}
  have h01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide)
  have hLaw01 : HasLaw (fun ω => X 0 ω + X 1 ω) (Po(ℝ, r + r)) P := by
    have h := h01.hasLaw_add_map_cast_poissonMeasure (hX 0) (hX 1)
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    rfl
  have hLaw01' : HasLaw (∑ j ∈ s, X j) (Po(ℝ, r + r)) P := by
    refine hLaw01.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [s, Finset.sum_apply]
  have hIndep_sum2 : IndepFun (∑ j ∈ s, X j) (X 2) P :=
    hind.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).aemeasurable) (by simp [s])
  have hLawS0 : HasLaw ((∑ j ∈ s, X j) + X 2) (Po(ℝ, (r + r) + r)) P :=
    hIndep_sum2.hasLaw_add_map_cast_poissonMeasure hLaw01' (hX 2)
  have hLawS : HasLaw (fun ω => X 0 ω + X 1 ω + X 2 ω) (Po(ℝ, (r + r) + r)) P := by
    refine hLawS0.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [s, Finset.sum_apply, Pi.add_apply]
  have hcomp : ∫ ω, (avg3 X ω) ^ 2 ∂P
      = ∫ x : ℝ, (x / 3) ^ 2 ∂Po(ℝ, (r + r) + r) := by
    have h := hLawS.integral_comp (f := fun x : ℝ => (x / 3) ^ 2)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => (x / 3) ^ 2) (Po(ℝ, (r + r) + r)))
    simpa [Function.comp_def, avg3] using h
  rw [hcomp]
  rw [show (fun x : ℝ => (x / 3) ^ 2) = fun x : ℝ => (1 / 9 : ℝ) * x ^ 2 by
    ext x; ring]
  rw [integral_const_mul]
  rw [poisson_second_moment ((r + r) + r)]
  have hcast : (((r + r) + r : ℝ≥0) : ℝ) = 3 * (r : ℝ) := by
    push_cast
    ring
  rw [hcast]
  ring


end

end awesome_exams.ma212.final.y2022_spring.p2_7
