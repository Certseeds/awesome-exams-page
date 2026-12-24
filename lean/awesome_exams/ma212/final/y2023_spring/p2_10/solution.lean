module

public import awesome_exams.ma212.final.y2023_spring.p2_10.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_10

open MeasureTheory ProbabilityTheory

public section

private lemma integrable_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hadd := hfa.add hfs
      have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        rw [Finset.sum_insert ha]
      rw [hfun]
      exact hadd

private lemma integral_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
        integrable_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        rw [Finset.sum_insert ha]
      rw [hfun, integral_add hfa hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma sampleVar210_eq (n : ℕ) (hn : (n : ℝ) ≠ 0) (x : Fin n → ℝ) :
    sampleVar210 x = ((n : ℝ) - 1)⁻¹ *
      ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * (sampleMean210 x) ^ 2) := by
  unfold sampleVar210
  congr 1
  have hmean : sampleMean210 x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := rfl
  have hsum : ∑ i : Fin n, x i = (n : ℝ) * sampleMean210 x := by
    rw [hmean]
    field_simp [hn]
  calc ∑ i : Fin n, (x i - sampleMean210 x) ^ 2
      = ∑ i : Fin n, ((x i) ^ 2 - 2 * sampleMean210 x * x i +
          (sampleMean210 x) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (∑ i : Fin n, (x i) ^ 2) - 2 * sampleMean210 x * (∑ i : Fin n, x i) +
          ∑ i : Fin n, (sampleMean210 x) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin n, (x i) ^ 2) - 2 * sampleMean210 x * ((n : ℝ) * sampleMean210 x) +
          (n : ℝ) * (sampleMean210 x) ^ 2 := by
        rw [hsum]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * (sampleMean210 x) ^ 2 := by
        ring

theorem p2_10 : p2_10_stmt := by
  intro n hn2 Ω _ P _ μ σ c hσ X hMem hMean hVar hIndep
  have hn : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  let M : Ω → ℝ := fun ω => sampleMean210 (fun i : Fin n => X i ω)
  let S : Ω → ℝ := fun ω => sampleVar210 (fun i : Fin n => X i ω)
  have hIntX : ∀ i : Fin n, Integrable (X i) P := fun i => (hMem i).integrable one_le_two
  have hMemSum : MemLp (fun ω => ∑ i : Fin n, X i ω) 2 P :=
    memLp_finsetSum Finset.univ (fun i _ => hMem i)
  have hMemM : MemLp M 2 P := hMemSum.const_mul ((n : ℝ)⁻¹)
  have hIntM : Integrable M P := hMemM.integrable one_le_two
  have hIntMSq : Integrable (fun ω => (M ω) ^ 2) P := hMemM.integrable_sq
  have hIntXiSq : ∀ i : Fin n, Integrable (fun ω => (X i ω) ^ 2) P :=
    fun i => (hMem i).integrable_sq
  have hIntSumSq : Integrable (fun ω => ∑ i : Fin n, (X i ω) ^ 2) P :=
    integrable_finset_sum Finset.univ (fun i _ => hIntXiSq i)
  -- expectation of the sample mean
  have hMeanM : ∫ ω, M ω ∂P = μ := by
    calc ∫ ω, M ω ∂P
        = ∫ ω, (n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) ∂P := rfl
      _ = (n : ℝ)⁻¹ * ∫ ω, (∑ i : Fin n, X i ω) ∂P := by
          rw [integral_const_mul]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, X i ω ∂P := by
          rw [integral_finset_sum Finset.univ (fun i _ => hIntX i)]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, μ := by
          refine congrArg ((n : ℝ)⁻¹ * ·) ?_
          exact Finset.sum_congr rfl (fun i _ => hMean i)
      _ = (n : ℝ)⁻¹ * ((n : ℝ) * μ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = μ := by field_simp [hnR]
  -- variance of the sample mean
  have hVarM : variance M P = σ ^ 2 / (n : ℝ) := by
    have hVarSum : variance (fun ω => ∑ i : Fin n, X i ω) P = (n : ℝ) * σ ^ 2 := by
      have h := IndepFun.variance_sum (μ := P) (X := X) (s := Finset.univ)
        (fun i _ => hMem i)
        (by
          intro i _ j _ hij
          exact hIndep.indepFun hij)
      have h' : variance (fun ω => ∑ i : Fin n, X i ω) P =
          ∑ i : Fin n, variance (X i) P := by
        have hfun : (∑ i : Fin n, X i : Ω → ℝ) = fun ω : Ω => ∑ i : Fin n, X i ω := by
          ext ω
          simp [Finset.sum_apply]
        rw [← hfun]
        exact h
      rw [h']
      simp [hVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hconst := variance_const_mul ((n : ℝ)⁻¹)
      (fun ω => ∑ i : Fin n, X i ω) P
    have hMfun : M = fun ω => (n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) := rfl
    rw [hMfun, hconst, hVarSum]
    field_simp [hnR]
  -- second moment of the sample mean
  have hMeanMSq : ∫ ω, (M ω) ^ 2 ∂P = σ ^ 2 / (n : ℝ) + μ ^ 2 := by
    have hv := variance_eq_sub (μ := P) hMemM
    change variance M P = ∫ ω, (M ω) ^ 2 ∂P - (∫ ω, M ω ∂P) ^ 2 at hv
    rw [hVarM, hMeanM] at hv
    linarith
  -- second moments of the observations
  have hXiSq : ∀ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂P = σ ^ 2 + μ ^ 2 := by
    intro i
    have hv := variance_eq_sub (μ := P) (hMem i)
    rw [hVar i, hMean i] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  -- expectation of the sample variance
  have hVarS : ∫ ω, S ω ∂P = σ ^ 2 := by
    have hEqFun : S = fun ω => ((n : ℝ) - 1)⁻¹ *
        ((∑ i : Fin n, (X i ω) ^ 2) - (n : ℝ) * (M ω) ^ 2) := by
      ext ω
      exact sampleVar210_eq n hnR (fun i : Fin n => X i ω)
    have hConstInt : Integrable (fun ω => (n : ℝ) * (M ω) ^ 2) P :=
      hIntMSq.const_mul (n : ℝ)
    have hIntDiff : Integrable (fun ω => (∑ i : Fin n, (X i ω) ^ 2) -
        (n : ℝ) * (M ω) ^ 2) P := hIntSumSq.sub hConstInt
    rw [hEqFun]
    calc ∫ ω, ((n : ℝ) - 1)⁻¹ *
          ((∑ i : Fin n, (X i ω) ^ 2) - (n : ℝ) * (M ω) ^ 2) ∂P
        = ((n : ℝ) - 1)⁻¹ * ∫ ω, ((∑ i : Fin n, (X i ω) ^ 2) -
            (n : ℝ) * (M ω) ^ 2) ∂P := by
          rw [integral_const_mul]
      _ = ((n : ℝ) - 1)⁻¹ * (∫ ω, (∑ i : Fin n, (X i ω) ^ 2) ∂P -
            ∫ ω, (n : ℝ) * (M ω) ^ 2 ∂P) := by
          rw [integral_sub hIntSumSq hConstInt]
      _ = ((n : ℝ) - 1)⁻¹ * ((∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂P) -
            (n : ℝ) * ∫ ω, (M ω) ^ 2 ∂P) := by
          rw [integral_finset_sum Finset.univ (fun i _ => hIntXiSq i),
            integral_const_mul]
      _ = ((n : ℝ) - 1)⁻¹ * ((∑ i : Fin n, (σ ^ 2 + μ ^ 2)) -
            (n : ℝ) * (σ ^ 2 / (n : ℝ) + μ ^ 2)) := by
          simp_rw [hXiSq, hMeanMSq]
      _ = σ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR, hn1]
          ring
  -- expectation of the unbiased estimator
  have hIntS : Integrable S P := by
    have hEqFun : S = fun ω => ((n : ℝ) - 1)⁻¹ *
        ((∑ i : Fin n, (X i ω) ^ 2) - (n : ℝ) * (M ω) ^ 2) := by
      ext ω
      exact sampleVar210_eq n hnR (fun i : Fin n => X i ω)
    rw [hEqFun]
    exact (hIntSumSq.sub (hIntMSq.const_mul (n : ℝ))).const_mul ((n : ℝ) - 1)⁻¹
  have hIntegral : ∫ ω : Ω, ((M ω) ^ 2 - c * S ω) ∂P =
      σ ^ 2 / (n : ℝ) + μ ^ 2 - c * σ ^ 2 := by
    rw [integral_sub hIntMSq (hIntS.const_mul c), integral_const_mul, hMeanMSq, hVarS]
  rw [hIntegral]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  constructor
  · intro h
    have hz : σ ^ 2 / (n : ℝ) - c * σ ^ 2 = 0 := by linarith
    have hz' : σ ^ 2 * ((n : ℝ)⁻¹ - c) = 0 := by
      rw [div_eq_mul_inv] at hz
      linarith
    have hc : (n : ℝ)⁻¹ - c = 0 := (mul_eq_zero.mp hz').resolve_left hσ2.ne'
    linarith
  · intro hc
    rw [hc]
    field_simp [hnR]
    ring

end

end awesome_exams.ma212.final.y2023_spring.p2_10
