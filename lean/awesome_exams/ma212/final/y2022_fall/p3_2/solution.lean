module

public import awesome_exams.ma212.final.y2022_fall.p3_2.statement
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p3_2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

public section

private lemma poisson_hasSum_id (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPmf r n * (n : ℝ)) (r : ℝ) := by
  have hf : HasSum (fun n : ℕ => poissonPmf r n) 1 := by
    simpa [poissonPmf] using ProbabilityTheory.hasSum_one_poissonMeasure r
  have hg : HasSum (fun n : ℕ => (r : ℝ) * poissonPmf r n) (r : ℝ) := by
    simpa using hf.mul_left (r : ℝ)
  have hpt : (fun n : ℕ => poissonPmf r (n + 1) * ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ => (r : ℝ) * poissonPmf r n := by
    funext n
    simp only [poissonPmf]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hfac, hn1]
  have hg' : HasSum (fun n : ℕ => poissonPmf r (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have hpt' : (fun n : ℕ => (r : ℝ) * poissonPmf r n) =
        fun n : ℕ => poissonPmf r (n + 1) * ((n + 1 : ℕ) : ℝ) := hpt.symm
    simpa [hpt'] using hg
  have hmain : HasSum (fun n : ℕ => poissonPmf r n * (n : ℝ))
      ((r : ℝ) + ∑ i ∈ Finset.range 1, poissonPmf r i * (i : ℝ)) :=
    (hasSum_nat_add_iff (f := fun n : ℕ => poissonPmf r n * (n : ℝ)) 1).mp hg'
  simpa using hmain

private lemma poisson_hasSum_sq (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPmf r n * (n : ℝ) ^ 2) ((r : ℝ) ^ 2 + (r : ℝ)) := by
  let g : ℕ → ℝ := fun n => poissonPmf r n * (n : ℝ) * ((n : ℝ) - 1)
  have hf : HasSum (fun n : ℕ => poissonPmf r n) 1 := by
    simpa [poissonPmf] using ProbabilityTheory.hasSum_one_poissonMeasure r
  have hquad_shift : HasSum (fun n : ℕ => (r : ℝ) ^ 2 * poissonPmf r n) ((r : ℝ) ^ 2) := by
    simpa using hf.mul_left ((r : ℝ) ^ 2)
  have hpt : (fun n : ℕ => g (n + 2)) = fun n : ℕ => (r : ℝ) ^ 2 * poissonPmf r n := by
    funext n
    simp only [g, poissonPmf]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [pow_succ, pow_succ]
    field_simp [hfac, hn1, hn2]
    ring
  have hquad_shift' : HasSum (fun n : ℕ => g (n + 2)) ((r : ℝ) ^ 2) := by
    have hpt' : (fun n : ℕ => (r : ℝ) ^ 2 * poissonPmf r n) =
        fun n : ℕ => g (n + 2) := hpt.symm
    simpa [hpt'] using hquad_shift
  have hquad_main : HasSum g
      (((r : ℝ) ^ 2) + ∑ i ∈ Finset.range 2, g i) :=
    (hasSum_nat_add_iff (f := g) 2).mp hquad_shift'
  have hsum0 : ∑ i ∈ Finset.range 2, g i = 0 := by
    simp [Finset.sum_range_succ, g, poissonPmf]
  have hquad : HasSum g ((r : ℝ) ^ 2) := by
    rw [hsum0, add_zero] at hquad_main
    exact hquad_main
  have hid : HasSum (fun n : ℕ => poissonPmf r n * (n : ℝ)) (r : ℝ) := poisson_hasSum_id r
  have hsum : HasSum (fun n : ℕ => g n + poissonPmf r n * (n : ℝ)) ((r : ℝ) ^ 2 + (r : ℝ)) :=
    hquad.add hid
  convert hsum using 2 with n
  simp only [g]
  ring

private lemma integral_poisson_id (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂ProbabilityTheory.poissonMeasure r = (r : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure (r := r) (f := fun n : ℕ => (n : ℝ))]
  simp only [smul_eq_mul]
  exact (poisson_hasSum_id r).tsum_eq

private lemma integral_poisson_sq (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r =
      (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure (r := r)
    (f := fun n : ℕ => (n : ℝ) ^ 2)]
  simp only [smul_eq_mul]
  exact (poisson_hasSum_sq r).tsum_eq

private lemma integrable_poisson_id (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (ProbabilityTheory.poissonMeasure r) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  have hsum := (poisson_hasSum_id r).summable
  refine hsum.congr ?_
  intro n
  simp only [Real.norm_eq_abs, Nat.cast_nonneg, abs_of_nonneg, poissonPmf]

private lemma integrable_poisson_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  have hsum := (poisson_hasSum_sq r).summable
  refine hsum.congr ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), poissonPmf]

private lemma memLp_poisson_id (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (ProbabilityTheory.poissonMeasure r) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (f := fun n : ℕ => (n : ℝ)) (measurable_from_nat.aestronglyMeasurable)]
  exact integrable_poisson_sq r

private lemma coord_integral_id (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    ∫ p : Fin 3 → ℕ, (p i : ℝ) ∂poissonTriple l = (l i : ℝ) := by
  dsimp [poissonTriple]
  rw [MeasureTheory.integral_comp_eval (μ := fun j : Fin 3 => ProbabilityTheory.poissonMeasure (l j))
    (i := i) (f := fun n : ℕ => (n : ℝ))
    (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable]
  exact integral_poisson_id (l i)

private lemma coord_integral_sq (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    ∫ p : Fin 3 → ℕ, (p i : ℝ) ^ 2 ∂poissonTriple l = (l i : ℝ) ^ 2 + (l i : ℝ) := by
  dsimp [poissonTriple]
  rw [MeasureTheory.integral_comp_eval (μ := fun j : Fin 3 => ProbabilityTheory.poissonMeasure (l j))
    (i := i) (f := fun n : ℕ => (n : ℝ) ^ 2)
    (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ) ^ 2)).aestronglyMeasurable]
  exact integral_poisson_sq (l i)

private lemma coord_integrable_id (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    Integrable (fun p : Fin 3 → ℕ => (p i : ℝ)) (poissonTriple l) := by
  dsimp [poissonTriple]
  exact MeasureTheory.integrable_comp_eval
    (μ := fun j : Fin 3 => ProbabilityTheory.poissonMeasure (l j))
    (i := i) (f := fun n : ℕ => (n : ℝ)) (integrable_poisson_id (l i))

private lemma coord_integrable_sq (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    Integrable (fun p : Fin 3 → ℕ => (p i : ℝ) ^ 2) (poissonTriple l) := by
  dsimp [poissonTriple]
  exact MeasureTheory.integrable_comp_eval
    (μ := fun j : Fin 3 => ProbabilityTheory.poissonMeasure (l j))
    (i := i) (f := fun n : ℕ => (n : ℝ) ^ 2) (integrable_poisson_sq (l i))

private lemma coord_memLp (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    MemLp (fun p : Fin 3 → ℕ => (p i : ℝ)) 2 (poissonTriple l) := by
  dsimp [poissonTriple]
  have h := (memLp_poisson_id (l i)).comp_measurePreserving
    (MeasureTheory.measurePreserving_eval
      (fun j : Fin 3 => ProbabilityTheory.poissonMeasure (l j)) i)
  simpa [Function.comp_def] using h

private lemma variance_coord (l : Fin 3 → ℝ≥0) (i : Fin 3) :
    ProbabilityTheory.variance (fun p : Fin 3 → ℕ => (p i : ℝ)) (poissonTriple l) =
      (l i : ℝ) := by
  haveI : IsProbabilityMeasure (poissonTriple l) := by
    unfold poissonTriple
    infer_instance
  have h := ProbabilityTheory.variance_eq_sub (μ := poissonTriple l)
    (X := fun p : Fin 3 → ℕ => (p i : ℝ)) (coord_memLp l i)
  simp only [Pi.pow_apply] at h
  rw [h, coord_integral_sq l i, coord_integral_id l i]
  ring

private lemma iIndep_coord (l : Fin 3 → ℝ≥0) :
    iIndepFun (fun i : Fin 3 => fun p : Fin 3 → ℕ => (p i : ℝ))
      (poissonTriple l) := by
  dsimp [poissonTriple]
  exact ProbabilityTheory.iIndepFun_pi
    (X := fun _ : Fin 3 => fun n : ℕ => (n : ℝ))
    (fun _ => (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ))).aemeasurable)

theorem p3_2_1 : p3_2_1_stmt := by
  intro l
  haveI : IsProbabilityMeasure (poissonTriple l) := by
    unfold poissonTriple
    infer_instance
  constructor
  · change ∫ p : Fin 3 → ℕ, ((p 0 : ℝ) + (p 1 : ℝ)) ∂poissonTriple l =
        (l 0 : ℝ) + (l 1 : ℝ)
    rw [MeasureTheory.integral_add (coord_integrable_id l 0) (coord_integrable_id l 1),
      coord_integral_id l 0, coord_integral_id l 1]
  · change ProbabilityTheory.variance
        ((fun p : Fin 3 → ℕ => (p 1 : ℝ)) + (fun p : Fin 3 → ℕ => (p 2 : ℝ)))
        (poissonTriple l) = (l 1 : ℝ) + (l 2 : ℝ)
    have hmem1 := coord_memLp l 1
    have hmem2 := coord_memLp l 2
    have hind := (iIndep_coord l).indepFun (show (1 : Fin 3) ≠ 2 by decide)
    rw [ProbabilityTheory.IndepFun.variance_add hmem1 hmem2 hind,
      variance_coord l 1, variance_coord l 2]

theorem p3_2_2 : p3_2_2_stmt := by
  intro l
  haveI : IsProbabilityMeasure (poissonTriple l) := by
    unfold poissonTriple
    infer_instance
  let c0 : (Fin 3 → ℕ) → ℝ := fun p => (p 0 : ℝ)
  let c1 : (Fin 3 → ℕ) → ℝ := fun p => (p 1 : ℝ)
  let c2 : (Fin 3 → ℕ) → ℝ := fun p => (p 2 : ℝ)
  have h0 : MemLp c0 2 (poissonTriple l) := coord_memLp l 0
  have h1 : MemLp c1 2 (poissonTriple l) := coord_memLp l 1
  have h2 : MemLp c2 2 (poissonTriple l) := coord_memLp l 2
  have hY : MemLp (c1 + c2) 2 (poissonTriple l) := h1.add h2
  have hInd := iIndep_coord l
  have hcov01 : ProbabilityTheory.covariance c0 c1 (poissonTriple l) = 0 :=
    ProbabilityTheory.IndepFun.covariance_eq_zero
      (hInd.indepFun (show (0 : Fin 3) ≠ 1 by decide)) h0 h1
  have hcov02 : ProbabilityTheory.covariance c0 c2 (poissonTriple l) = 0 :=
    ProbabilityTheory.IndepFun.covariance_eq_zero
      (hInd.indepFun (show (0 : Fin 3) ≠ 2 by decide)) h0 h2
  have hcov12 : ProbabilityTheory.covariance c1 c2 (poissonTriple l) = 0 :=
    ProbabilityTheory.IndepFun.covariance_eq_zero
      (hInd.indepFun (show (1 : Fin 3) ≠ 2 by decide)) h1 h2
  change ProbabilityTheory.covariance (c0 + c1) (c1 + c2) (poissonTriple l) = (l 1 : ℝ)
  rw [ProbabilityTheory.covariance_add_left (X := c0) (Y := c1) (Z := c1 + c2) h0 h1 hY,
    ProbabilityTheory.covariance_add_right (X := c0) (Y := c1) (Z := c2) h0 h1 h2,
    ProbabilityTheory.covariance_add_right (X := c1) (Y := c1) (Z := c2) h1 h1 h2,
    hcov01, hcov02, hcov12,
    ProbabilityTheory.covariance_self (μ := poissonTriple l) h1.aemeasurable,
    variance_coord l 1]
  ring

private lemma tripleMeasure_single (l : Fin 3 → ℝ≥0) (a b c : ℕ) :
    (poissonTriple l).real {p : Fin 3 → ℕ | p 0 = a ∧ p 1 = b ∧ p 2 = c} =
      poissonPmf (l 0) a * poissonPmf (l 1) b * poissonPmf (l 2) c := by
  let g : Fin 3 → ℕ := fun t => if t = 0 then a else if t = 1 then b else c
  have hset : {p : Fin 3 → ℕ | p 0 = a ∧ p 1 = b ∧ p 2 = c} = {g} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext t
      fin_cases t <;> simp [g, h0, h1, h2]
    · intro h
      rw [h]
      refine ⟨?_, ?_, ?_⟩ <;> simp [g]
  rw [hset, Measure.real_def, poissonTriple, Measure.pi_singleton, Fin.prod_univ_three]
  simp only [g]
  norm_num
  simp only [← Measure.real_def]
  simp only [ProbabilityTheory.poissonMeasure_real_singleton, poissonPmf]

theorem p3_2_3 : p3_2_3_stmt := by
  intro l i j
  haveI : IsProbabilityMeasure (poissonTriple l) := by
    unfold poissonTriple
    infer_instance
  let S : Set (Fin 3 → ℕ) := {p | Xnat p = i ∧ Ynat p = j}
  let F : ℕ → Set (Fin 3 → ℕ) := fun k =>
    {p | p 0 = i - k ∧ p 1 = k ∧ p 2 = j - k}
  have hS : S = ⋃ k ∈ Finset.range (min i j + 1), F k := by
    ext p
    simp only [S, F, Xnat, Ynat, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨p 1, ?_, ?_⟩
      · have hi : p 1 ≤ i := by omega
        have hj : p 1 ≤ j := by omega
        exact Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hi, hj⟩)
      · refine ⟨?_, rfl, ?_⟩ <;> omega
    · rintro ⟨k, hk, h0, h1, h2⟩
      constructor <;> omega
  have hpair : (↑(Finset.range (min i j + 1)) : Set ℕ).PairwiseDisjoint F := by
    rw [Set.pairwiseDisjoint_iff]
    intro a ha b hb hne
    rcases hne with ⟨p, hpa, hpb⟩
    exact hpa.2.1.symm.trans hpb.2.1
  have hmeasF : ∀ k ∈ Finset.range (min i j + 1), MeasurableSet (F k) := by
    intro k hk
    have h0 : MeasurableSet {p : Fin 3 → ℕ | p 0 = i - k} := by
      change MeasurableSet ((fun p : Fin 3 → ℕ => p 0) ⁻¹' {i - k})
      exact MeasurableSet.preimage (measurableSet_singleton (i - k))
        (measurable_pi_apply (0 : Fin 3))
    have h1 : MeasurableSet {p : Fin 3 → ℕ | p 1 = k} := by
      change MeasurableSet ((fun p : Fin 3 → ℕ => p 1) ⁻¹' {k})
      exact MeasurableSet.preimage (measurableSet_singleton k)
        (measurable_pi_apply (1 : Fin 3))
    have h2 : MeasurableSet {p : Fin 3 → ℕ | p 2 = j - k} := by
      change MeasurableSet ((fun p : Fin 3 → ℕ => p 2) ⁻¹' {j - k})
      exact MeasurableSet.preimage (measurableSet_singleton (j - k))
        (measurable_pi_apply (2 : Fin 3))
    have hsetF : F k =
        {p : Fin 3 → ℕ | p 0 = i - k} ∩
          ({p : Fin 3 → ℕ | p 1 = k} ∩ {p : Fin 3 → ℕ | p 2 = j - k}) := by
      ext p
      simp [F, Set.mem_inter_iff, and_assoc]
    rw [hsetF]
    exact h0.inter (h1.inter h2)
  change (poissonTriple l).real S =
    ∑ k ∈ Finset.range (min i j + 1),
      poissonPmf (l 0) (i - k) * poissonPmf (l 1) k * poissonPmf (l 2) (j - k)
  rw [hS, MeasureTheory.measureReal_biUnion_finset hpair hmeasF]
  apply Finset.sum_congr rfl
  intro k hk
  exact tripleMeasure_single l (i - k) k (j - k)

theorem p3_2 : p3_2_stmt := ⟨p3_2_1, p3_2_2, p3_2_3⟩

end

end awesome_exams.ma212.final.y2022_fall.p3_2
