module

public import awesome_exams.ma212.final.y2022_spring.p3_4.statement
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p3_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

public section

private lemma partialSum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i : ℕ, HasLaw (X i) (gaussianReal 2 5) P)
    (hind : iIndepFun X P) :
    ∀ n : ℕ, HasLaw (partialSum34 X n)
      (gaussianReal ((n : ℝ) * 2) ((n : ℝ≥0) * 5)) P := by
  intro n
  induction n with
  | zero =>
    have hfun : partialSum34 X 0 =ᵐ[P] fun _ => (0 : ℝ) :=
      Filter.Eventually.of_forall fun ω => by simp [partialSum34]
    have h : HasLaw (partialSum34 X 0) (Measure.dirac (0 : ℝ)) P :=
      hasLaw_dirac_of_ae_eq hfun
    simpa using h
  | succ n ih =>
    have hIndep : IndepFun (partialSum34 X n) (X n) P := by
      have h1 := hind.indepFun_finsetSum_of_notMem₀
        (fun i => (hX i).aemeasurable) (s := Finset.range n) (i := n) (by simp)
      convert h1 using 1
      ext ω
      simp [partialSum34, Finset.sum_apply]
    have hadd := hIndep.hasLaw_add ih (hX n)
    rw [gaussianReal_conv_gaussianReal] at hadd
    have hfun : partialSum34 X (n + 1) = partialSum34 X n + X n := by
      ext ω
      simp [partialSum34, Finset.sum_range_succ, Pi.add_apply]
    have hadd' : HasLaw (partialSum34 X (n + 1))
        (gaussianReal ((n : ℝ) * 2 + 2) ((n : ℝ≥0) * 5 + 5)) P := by
      rw [hfun]
      exact hadd
    have hmeas_eq : gaussianReal ((n : ℝ) * 2 + 2) ((n : ℝ≥0) * 5 + 5)
        = gaussianReal (((n + 1 : ℕ) : ℝ) * 2) (((n + 1 : ℕ) : ℝ≥0) * 5) := by
      rw [gaussianReal_ext_iff]
      constructor
      · push_cast; ring
      · ext; push_cast; ring
    simpa [hmeas_eq] using hadd'

private lemma cov_inner {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i : ℕ, HasLaw (X i) (gaussianReal 2 5) P)
    (hind : iIndepFun X P) (i n : ℕ) (hi : i < n) :
    ∑ j ∈ Finset.range n, cov[X i, X j; P] = 5 := by
  have hmem : ∀ k : ℕ, MemLp (X k) 2 P := fun k =>
    (hX k).memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  have hdiag : cov[X i, X i; P] = 5 := by
    rw [covariance_self (hX i).aemeasurable, (hX i).variance_eq]
    simp
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact hdiag
  · intro b _ hbi
    rw [(hind.indepFun (Ne.symm hbi)).covariance_eq_zero (hmem i) (hmem b)]

private lemma variance_partial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i : ℕ, HasLaw (X i) (gaussianReal 2 5) P)
    (hind : iIndepFun X P) (n : ℕ) :
    Var[partialSum34 X n; P] = (n : ℝ) * 5 := by
  have hmem : ∀ k : ℕ, MemLp (X k) 2 P := fun k =>
    (hX k).memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  have hfun : partialSum34 X n = ∑ i ∈ Finset.range n, X i := by
    ext ω
    simp [partialSum34, Finset.sum_apply]
  rw [hfun, variance_sum' (fun i _ => hmem i)]
  have hinner : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[X i, X j; P] = 5 := by
    intro i hi
    exact cov_inner P X hX hind i n (Finset.mem_range.mp hi)
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma covariance_10_20 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i : ℕ, HasLaw (X i) (gaussianReal 2 5) P)
    (hind : iIndepFun X P) :
    cov[partialSum34 X 10, partialSum34 X 20; P] = 50 := by
  have hmem : ∀ k : ℕ, MemLp (X k) 2 P := fun k =>
    (hX k).memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  have hfun10 : partialSum34 X 10 = ∑ i ∈ Finset.range 10, X i := by
    ext ω; simp [partialSum34, Finset.sum_apply]
  have hfun20 : partialSum34 X 20 = ∑ j ∈ Finset.range 20, X j := by
    ext ω; simp [partialSum34, Finset.sum_apply]
  have hmem20 : MemLp (∑ j ∈ Finset.range 20, X j) 2 P :=
    memLp_finsetSum' (Finset.range 20) (fun j _ => hmem j)
  rw [hfun10, hfun20, covariance_sum_left' (fun i _ => hmem i) hmem20]
  have hinner : ∀ i ∈ Finset.range 10,
      cov[X i, ∑ j ∈ Finset.range 20, X j; P] = 5 := by
    intro i hi
    rw [covariance_sum_right' (fun j _ => hmem j) (hmem i)]
    exact cov_inner P X hX hind i 20 (by
      have hilt := Finset.mem_range.mp hi
      omega)
  rw [Finset.sum_congr rfl hinner]
  simp
  norm_num


theorem p3_4_1 : p3_4_1_stmt := by
  intro Ω _ P _ X hsample
  obtain ⟨hX, hind⟩ := hsample
  have hl10 := partialSum_law P X hX hind 10
  have hl20 := partialSum_law P X hX hind 20
  have h10 : HasLaw (partialSum34 X 10) (gaussianReal 20 50) P := by
    convert hl10 using 2 <;> norm_num
  have h20 : HasLaw (partialSum34 X 20) (gaussianReal 40 100) P := by
    convert hl20 using 2 <;> norm_num
  refine ⟨h10, h20, ?_⟩
  have hdiv := gaussianReal_div_const h20 20
  convert hdiv using 2
  · norm_num
  · apply NNReal.eq
    push_cast
    norm_num

theorem p3_4_2 : p3_4_2_stmt := by
  intro Ω _ P _ X hsample
  obtain ⟨hX, hind⟩ := hsample
  have hcov := covariance_10_20 P X hX hind
  refine ⟨hcov, ?_⟩
  unfold corrCoeff34
  rw [hcov, variance_partial P X hX hind 10, variance_partial P X hX hind 20]
  have hsqrt : Real.sqrt ((((10 : ℕ) : ℝ) * 5) * (((20 : ℕ) : ℝ) * 5)) = 50 * Real.sqrt 2 := by
    rw [show ((((10 : ℕ) : ℝ) * 5) * (((20 : ℕ) : ℝ) * 5)) = 5000 by norm_num]
    rw [show (5000 : ℝ) = 50 ^ 2 * 2 by norm_num]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  nlinarith


theorem p3_4 : p3_4_stmt := ⟨p3_4_1, p3_4_2⟩

end

end awesome_exams.ma212.final.y2022_spring.p3_4
