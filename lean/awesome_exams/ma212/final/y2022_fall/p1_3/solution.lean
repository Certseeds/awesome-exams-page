module

public import awesome_exams.ma212.final.y2022_fall.p1_3.statement
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_3

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

public section

private lemma poisson_hasSum_id (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ)) (r : ℝ) := by
  let f : ℕ → ℝ := fun n =>
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hf : HasSum f 1 := ProbabilityTheory.hasSum_one_poissonMeasure r
  have hg : HasSum (fun n : ℕ => (r : ℝ) * f n) (r : ℝ) := by
    simpa using hf.mul_left (r : ℝ)
  have hpt : (fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => (r : ℝ) * f n := by
    funext n
    simp only [f]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfac, hn1]
  have hg' : HasSum (fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have hpt' : (fun n : ℕ => (r : ℝ) * f n) =
        fun n : ℕ => f (n + 1) * ((n + 1 : ℕ) : ℝ) := hpt.symm
    simpa [hpt'] using hg
  have hmain : HasSum (fun n : ℕ => f n * (n : ℝ))
      ((r : ℝ) + ∑ i ∈ Finset.range 1, f i * (i : ℝ)) :=
    (hasSum_nat_add_iff (f := fun n : ℕ => f n * (n : ℝ)) 1).mp hg'
  simpa using hmain

private lemma integral_id_poissonReal (r : ℝ≥0) :
    ∫ x : ℝ, x ∂poissonReal r = (r : ℝ) := by
  change ∫ x : ℝ, x ∂((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ)
  rw [MeasureTheory.integral_map (μ := ProbabilityTheory.poissonMeasure r)
    (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ => x)
    (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
    aestronglyMeasurable_id]
  rw [ProbabilityTheory.integral_poissonMeasure (r := r) (f := fun n : ℕ => (n : ℝ))]
  simp only [smul_eq_mul]
  exact (poisson_hasSum_id r).tsum_eq

private lemma integrable_id_poissonReal (r : ℝ≥0) :
    Integrable (fun x : ℝ => x) (poissonReal r) := by
  change Integrable (fun x : ℝ => x)
    ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
  have hcomp : Integrable ((fun x : ℝ => x) ∘ (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.poissonMeasure r) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    have hsum := (poisson_hasSum_id r).summable
    refine hsum.congr ?_
    intro n
    simp only [Function.comp_apply, Real.norm_eq_abs, Nat.cast_nonneg, abs_of_nonneg]
  rw [MeasureTheory.integrable_map_measure (μ := ProbabilityTheory.poissonMeasure r)
    (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => x)
    aestronglyMeasurable_id (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable]
  exact hcomp

theorem p1_3 : p1_3_stmt := by
  intro lam Ω _ μ _ X hm hInd hmap
  have hint0int : ∫ x : Ω, X 0 x ∂μ = (lam : ℝ) := by
    have hmapint : ∫ x : Ω, X 0 x ∂μ = ∫ y : ℝ, y ∂(μ.map (X 0)) :=
      (MeasureTheory.integral_map (μ := μ) (φ := X 0) (f := fun y : ℝ => y)
        (hm 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hmap 0] at hmapint
    rw [hmapint]
    exact integral_id_poissonReal lam
  have hint : Integrable (X 0) μ := by
    have hg : AEStronglyMeasurable (fun y : ℝ => y) (μ.map (X 0)) := by
      rw [hmap 0]
      exact aestronglyMeasurable_id
    have hleft : Integrable (fun y : ℝ => y) (μ.map (X 0)) := by
      rw [hmap 0]
      exact integrable_id_poissonReal lam
    have hcomp := (MeasureTheory.integrable_map_measure (μ := μ) (f := X 0)
      (g := fun y : ℝ => y) hg (hm 0).aemeasurable).mp hleft
    exact hcomp
  have hindep : Pairwise (Function.onFun (fun x1 x2 => x1 ⟂ᵢ[μ] x2) X) := by
    intro i j hij
    exact hInd.indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    exact IdentDistrib.mk (hm i).aemeasurable (hm 0).aemeasurable
      ((hmap i).trans (hmap 0).symm)
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  have hae' : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 (lam : ℝ)) := by
    filter_upwards [hae] with ω hω
    rw [hint0int] at hω
    refine hω.congr' ?_
    filter_upwards with n
    ring
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae ?_ hae'
  intro n
  apply Measurable.aestronglyMeasurable
  exact Measurable.const_mul (Finset.measurable_sum (Finset.range n)
    (fun i _ => hm i)) (1 / (n : ℝ))

end

end awesome_exams.ma212.final.y2022_fall.p1_3
