module

public import awesome_exams.ma212.final.y2022_fall.p2_7.statement
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_7

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

public section

private noncomputable def poisPmf (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

private lemma poisson_hasSum_id (r : ℝ≥0) :
    HasSum (fun n : ℕ => poisPmf r n * (n : ℝ)) (r : ℝ) := by
  have hf : HasSum (poisPmf r) 1 := ProbabilityTheory.hasSum_one_poissonMeasure r
  have hg : HasSum (fun n : ℕ => (r : ℝ) * poisPmf r n) (r : ℝ) := by
    simpa using hf.mul_left (r : ℝ)
  have hpt : (fun n : ℕ => poisPmf r (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => (r : ℝ) * poisPmf r n := by
    funext n
    simp only [poisPmf]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfac, hn1]
  have hg' : HasSum (fun n : ℕ => poisPmf r (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have hpt' : (fun n : ℕ => (r : ℝ) * poisPmf r n) =
        fun n : ℕ => poisPmf r (n + 1) * ((n + 1 : ℕ) : ℝ) := hpt.symm
    simpa [hpt'] using hg
  have hmain : HasSum (fun n : ℕ => poisPmf r n * (n : ℝ))
      ((r : ℝ) + ∑ i ∈ Finset.range 1, poisPmf r i * (i : ℝ)) :=
    (hasSum_nat_add_iff (f := fun n : ℕ => poisPmf r n * (n : ℝ)) 1).mp hg'
  simpa using hmain

private lemma poisson_hasSum_sq (r : ℝ≥0) :
    HasSum (fun n : ℕ => poisPmf r n * (n : ℝ) ^ 2) ((r : ℝ) ^ 2 + (r : ℝ)) := by
  let g : ℕ → ℝ := fun n => poisPmf r n * (n : ℝ) * ((n : ℝ) - 1)
  have hf : HasSum (poisPmf r) 1 := ProbabilityTheory.hasSum_one_poissonMeasure r
  have hquad_shift : HasSum (fun n : ℕ => (r : ℝ) ^ 2 * poisPmf r n) ((r : ℝ) ^ 2) := by
    simpa using hf.mul_left ((r : ℝ) ^ 2)
  have hpt : (fun n : ℕ => g (n + 2)) = fun n : ℕ => (r : ℝ) ^ 2 * poisPmf r n := by
    funext n
    simp only [g, poisPmf]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [pow_succ, pow_succ]
    field_simp [hfac, hn1, hn2]
    ring
  have hquad_shift' : HasSum (fun n : ℕ => g (n + 2)) ((r : ℝ) ^ 2) := by
    have hpt' : (fun n : ℕ => (r : ℝ) ^ 2 * poisPmf r n) = fun n : ℕ => g (n + 2) := hpt.symm
    simpa [hpt'] using hquad_shift
  have hquad_main : HasSum g
      (((r : ℝ) ^ 2) + ∑ i ∈ Finset.range 2, g i) :=
    (hasSum_nat_add_iff (f := g) 2).mp hquad_shift'
  have hsum0 : ∑ i ∈ Finset.range 2, g i = 0 := by
    simp [Finset.sum_range_succ, g]
  have hquad : HasSum g ((r : ℝ) ^ 2) := by
    rw [hsum0, add_zero] at hquad_main
    exact hquad_main
  have hid : HasSum (fun n : ℕ => poisPmf r n * (n : ℝ)) (r : ℝ) := poisson_hasSum_id r
  have hsum : HasSum (fun n : ℕ => g n + poisPmf r n * (n : ℝ)) ((r : ℝ) ^ 2 + (r : ℝ)) :=
    hquad.add hid
  convert hsum using 2 with n
  simp only [g]
  ring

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

private lemma integral_sq_poissonReal (r : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂poissonReal r = (r : ℝ) ^ 2 + (r : ℝ) := by
  change ∫ x : ℝ, x ^ 2 ∂((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
    (r : ℝ) ^ 2 + (r : ℝ)
  rw [MeasureTheory.integral_map (μ := ProbabilityTheory.poissonMeasure r)
    (φ := (Nat.cast : ℕ → ℝ)) (f := fun x : ℝ => x ^ 2)
    (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
    (by fun_prop)]
  rw [ProbabilityTheory.integral_poissonMeasure (r := r) (f := fun n : ℕ => (n : ℝ) ^ 2)]
  simp only [smul_eq_mul]
  exact (poisson_hasSum_sq r).tsum_eq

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
    simp only [Function.comp_apply, Real.norm_eq_abs, Nat.cast_nonneg, abs_of_nonneg, poisPmf]
  rw [MeasureTheory.integrable_map_measure (μ := ProbabilityTheory.poissonMeasure r)
    (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => x)
    aestronglyMeasurable_id (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable]
  exact hcomp

private lemma integrable_sq_poissonReal (r : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (poissonReal r) := by
  change Integrable (fun x : ℝ => x ^ 2)
    ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
  have hcomp : Integrable ((fun x : ℝ => x ^ 2) ∘ (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.poissonMeasure r) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    have hsum := (poisson_hasSum_sq r).summable
    refine hsum.congr ?_
    intro n
    simp only [Function.comp_apply, poisPmf]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  rw [MeasureTheory.integrable_map_measure (μ := ProbabilityTheory.poissonMeasure r)
    (f := (Nat.cast : ℕ → ℝ)) (g := fun x : ℝ => x ^ 2)
    (by fun_prop) (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable]
  exact hcomp

theorem p2_7 : p2_7_stmt := by
  intro Ω _ μ _ X hm hInd hmap
  have hint2_int : ∫ x : Ω, (X 0 x) ^ 2 ∂μ = 6 := by
    have hmapint : ∫ x : Ω, (X 0 x) ^ 2 ∂μ =
        ∫ y : ℝ, y ^ 2 ∂(μ.map (X 0)) :=
      (MeasureTheory.integral_map (μ := μ) (φ := X 0) (f := fun y : ℝ => y ^ 2)
        (hm 0).aemeasurable (by fun_prop)).symm
    rw [hmap 0] at hmapint
    rw [hmapint, integral_sq_poissonReal (2 : ℝ≥0)]
    norm_num
  have hint2 : Integrable (fun ω : Ω => (X 0 ω) ^ 2) μ := by
    have hg : AEStronglyMeasurable (fun y : ℝ => y ^ 2) (μ.map (X 0)) := by
      rw [hmap 0]
      exact (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y ^ 2) (poissonReal 2))
    have hleft : Integrable (fun y : ℝ => y ^ 2) (μ.map (X 0)) := by
      rw [hmap 0]
      exact integrable_sq_poissonReal 2
    have hcomp := (MeasureTheory.integrable_map_measure (μ := μ) (f := X 0)
      (g := fun y : ℝ => y ^ 2) hg (hm 0).aemeasurable).mp hleft
    exact hcomp
  have hInd2 : iIndepFun (fun i : ℕ => fun ω : Ω => (X i ω) ^ 2) μ := by
    refine hInd.comp (fun _ : ℕ => fun x : ℝ => x ^ 2) ?_
    intro _
    exact by fun_prop
  have hindep : Pairwise (Function.onFun (fun x1 x2 => x1 ⟂ᵢ[μ] x2)
      (fun i : ℕ => fun ω : Ω => (X i ω) ^ 2)) := by
    intro i j hij
    exact hInd2.indepFun hij
  have hident : ∀ i : ℕ,
      IdentDistrib (fun ω : Ω => (X i ω) ^ 2) (fun ω : Ω => (X 0 ω) ^ 2) μ μ := by
    intro i
    have hmapi : μ.map (fun ω : Ω => (X i ω) ^ 2) =
        (μ.map (X i)).map (fun x : ℝ => x ^ 2) := by
      have h := Measure.map_map (μ := μ) (g := fun x : ℝ => x ^ 2) (f := X i)
        (by fun_prop) (hm i)
      rw [h]
      rfl
    have hmap0 : μ.map (fun ω : Ω => (X 0 ω) ^ 2) =
        (μ.map (X 0)).map (fun x : ℝ => x ^ 2) := by
      have h := Measure.map_map (μ := μ) (g := fun x : ℝ => x ^ 2) (f := X 0)
        (by fun_prop) (hm 0)
      rw [h]
      rfl
    exact IdentDistrib.mk ((hm i).pow_const 2).aemeasurable ((hm 0).pow_const 2).aemeasurable
      (by rw [hmapi, hmap0, hmap i, hmap 0])
  have hae := ProbabilityTheory.strong_law_ae_real
    (fun i : ℕ => fun ω : Ω => (X i ω) ^ 2) hint2 hindep hident
  have hae' : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (X i ω) ^ 2) atTop (𝓝 (6 : ℝ)) := by
    filter_upwards [hae] with ω hω
    rw [hint2_int] at hω
    refine hω.congr' ?_
    filter_upwards with n
    ring
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae ?_ hae'
  intro n
  apply Measurable.aestronglyMeasurable
  refine Measurable.const_mul ?_ (1 / (n : ℝ))
  refine Finset.measurable_sum (Finset.range n) ?_
  intro i _
  exact (hm i).pow_const 2

end

end awesome_exams.ma212.final.y2022_fall.p2_7
