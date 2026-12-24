module

public import awesome_exams.ma212.final.y2022_fall.p2_8.statement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_8

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

public section

private noncomputable def binMap (p : BinomialParam) : Measure ℝ :=
  (ProbabilityTheory.binomial 6 p).map (Nat.cast : ℕ → ℝ)

private lemma integral_id_bin (p : BinomialParam) :
    ∫ y : ℝ, y ∂binMap p = 6 * p.val := by
  change ∫ y : ℝ, y
    ∂((ProbabilityTheory.binomial 6 p).map (Nat.cast : ℕ → ℝ)) = 6 * p.val
  rw [ProbabilityTheory.integral_map_cast_binomial (R := ℝ) (n := 6) (p := p)
    (f := fun x : ℝ => x)]
  simp only [smul_eq_mul]
  have hsum7 : (∑ k ≤ 6,
        (Nat.choose 6 k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (6 - k) * (k : ℝ)) =
      ∑ k ∈ Finset.range 7,
        (Nat.choose 6 k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (6 - k) * (k : ℝ) := by
    rw [show (Finset.Iic 6 : Finset ℕ) = Finset.range 7 by
      ext k
      simp [Nat.lt_succ_iff]]
  rw [hsum7]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

private lemma integral_sq_bin (p : BinomialParam) :
    ∫ y : ℝ, y ^ 2 ∂binMap p = 6 * p.val + 30 * p.val ^ 2 := by
  change ∫ y : ℝ, y ^ 2
    ∂((ProbabilityTheory.binomial 6 p).map (Nat.cast : ℕ → ℝ)) =
      6 * p.val + 30 * p.val ^ 2
  rw [ProbabilityTheory.integral_map_cast_binomial (R := ℝ) (n := 6) (p := p)
    (f := fun x : ℝ => x ^ 2)]
  simp only [smul_eq_mul]
  have hsum7 : (∑ k ≤ 6,
        (Nat.choose 6 k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (6 - k) * (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range 7,
        (Nat.choose 6 k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (6 - k) * (k : ℝ) ^ 2 := by
    rw [show (Finset.Iic 6 : Finset ℕ) = Finset.range 7 by
      ext k
      simp [Nat.lt_succ_iff]]
  rw [hsum7]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

private lemma memLp_id_bin (p : BinomialParam) :
    MemLp (fun y : ℝ => y) 2 (binMap p) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (f := fun y : ℝ => y) (by fun_prop)]
  change Integrable (fun y : ℝ => y ^ 2)
    ((ProbabilityTheory.binomial 6 p).map (Nat.cast : ℕ → ℝ))
  exact ProbabilityTheory.integrable_map_cast_binomial (n := 6) (p := p)
    (f := fun y : ℝ => y ^ 2)

private lemma integrable_id_bin (p : BinomialParam) :
    Integrable (fun y : ℝ => y) (binMap p) :=
  ProbabilityTheory.integrable_map_cast_binomial (n := 6) (p := p)
    (f := fun y : ℝ => y)

private lemma integrable_sq_bin (p : BinomialParam) :
    Integrable (fun y : ℝ => y ^ 2) (binMap p) :=
  ProbabilityTheory.integrable_map_cast_binomial (n := 6) (p := p)
    (f := fun y : ℝ => y ^ 2)

private lemma variance_id_bin (p : BinomialParam) :
    ProbabilityTheory.variance (fun y : ℝ => y) (binMap p) =
      6 * p.val * (1 - p.val) := by
  haveI : IsProbabilityMeasure (binMap p) := by
    unfold binMap
    infer_instance
  have hmem := memLp_id_bin p
  have h := ProbabilityTheory.variance_eq_sub (μ := binMap p)
    (X := fun y : ℝ => y) hmem
  simp only [Pi.pow_apply] at h
  rw [h, integral_sq_bin p, integral_id_bin p]
  ring

private lemma sum_sq_sub_sampleMean {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) :
    ∑ i : Fin n, (X i - sampleMean n X) ^ 2 =
      ∑ i : Fin n, (X i) ^ 2 - (n : ℝ) * (sampleMean n X) ^ 2 := by
  let m := sampleMean n X
  change ∑ i : Fin n, (X i - m) ^ 2 = ∑ i : Fin n, (X i) ^ 2 - (n : ℝ) * m ^ 2
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnm : (n : ℝ) * m = ∑ i : Fin n, X i := by
    simp only [m, sampleMean]
    field_simp [hn0]
  have h1 : ∑ i : Fin n, (X i - m) ^ 2 =
      (∑ i : Fin n, (X i) ^ 2) - 2 * m * (∑ i : Fin n, X i) +
        (n : ℝ) * m ^ 2 := by
    simp_rw [show ∀ i : Fin n, (X i - m) ^ 2 = (X i) ^ 2 - 2 * m * X i + m ^ 2 by
      intro i; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, ← hnm]
  ring

theorem p2_8 : p2_8_stmt := by
  intro n hn p hp0 hp1 k
  let ν : Measure ℝ := binMap p
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ν)
  haveI hνprob : IsProbabilityMeasure ν := by
    dsimp [ν, binMap]
    infer_instance
  haveI hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  change (∫ X : Fin n → ℝ, (sampleMean n X - k * sampleVariance n X) ∂μ =
      6 * p.val ^ 2) ↔ k = 1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcoord_mean : ∀ i : Fin n, ∫ X : Fin n → ℝ, X i ∂μ = 6 * p.val := by
    intro i
    dsimp [μ]
    rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => ν)
      (f := fun y : ℝ => y) aestronglyMeasurable_id]
    exact integral_id_bin p
  have hcoord_sq : ∀ i : Fin n,
      ∫ X : Fin n → ℝ, (X i) ^ 2 ∂μ = 6 * p.val + 30 * p.val ^ 2 := by
    intro i
    dsimp [μ]
    rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => ν)
      (f := fun y : ℝ => y ^ 2) (by fun_prop)]
    exact integral_sq_bin p
  have hcoord_int : ∀ i : Fin n,
      Integrable (fun X : Fin n → ℝ => X i) μ := by
    intro i
    dsimp [μ]
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => ν)
      (f := fun y : ℝ => y) (integrable_id_bin p)
  have hcoord_sq_int : ∀ i : Fin n,
      Integrable (fun X : Fin n → ℝ => (X i) ^ 2) μ := by
    intro i
    dsimp [μ]
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => ν)
      (f := fun y : ℝ => y ^ 2) (integrable_sq_bin p)
  have hmem_coord : ∀ i : Fin n,
      MemLp (fun X : Fin n → ℝ => X i) 2 μ := by
    intro i
    dsimp [μ]
    have h := (memLp_id_bin p).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i)
    simpa [Function.comp_def] using h
  have hmem_sum : MemLp (fun X : Fin n → ℝ => ∑ i : Fin n, X i) 2 μ := by
    classical
    have aux : ∀ s : Finset (Fin n),
        MemLp (fun X : Fin n → ℝ => ∑ i ∈ s, X i) 2 μ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (MeasureTheory.memLp_const (μ := μ) (p := 2) (0 : ℝ))
      | insert a s ha ih =>
          have heq : (fun X : Fin n → ℝ => ∑ i ∈ insert a s, X i) =
              fun X => X a + ∑ i ∈ s, X i := by
            funext X
            rw [Finset.sum_insert ha]
          rw [heq]
          exact (hmem_coord a).add ih
    simpa using aux Finset.univ
  have hmean_sample : ∫ X : Fin n → ℝ, sampleMean n X ∂μ = 6 * p.val := by
    simp only [sampleMean]
    rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_finsetSum (Finset.univ)
      (f := fun i : Fin n => fun X : Fin n → ℝ => X i)
      (fun i _ => hcoord_int i)]
    simp only [hcoord_mean]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hvar_sum : ProbabilityTheory.variance
      (fun X : Fin n → ℝ => ∑ i : Fin n, X i) μ =
      (n : ℝ) * (6 * p.val * (1 - p.val)) := by
    have h := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => ν)
      (X := fun _ : Fin n => (fun y : ℝ => y)) (fun _ => memLp_id_bin p)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [show ProbabilityTheory.variance (fun y : ℝ => y) ν =
        6 * p.val * (1 - p.val) from variance_id_bin p] at h
    have hfun : (∑ i : Fin n, fun ω : Fin n → ℝ => ω i) =
        fun X : Fin n → ℝ => ∑ i : Fin n, X i := by
      funext X
      simp
    rw [hfun] at h
    simpa [μ, ν] using h
  have hmem_mean : MemLp (fun X : Fin n → ℝ => sampleMean n X) 2 μ := by
    have h := hmem_sum.const_mul (n : ℝ)⁻¹
    simpa [sampleMean] using h
  have hvar_sampleMean : ProbabilityTheory.variance
      (fun X : Fin n → ℝ => sampleMean n X) μ =
      (n : ℝ)⁻¹ * (6 * p.val * (1 - p.val)) := by
    simp only [sampleMean]
    have h := ProbabilityTheory.variance_const_mul (μ := μ) (n : ℝ)⁻¹
      (fun X : Fin n → ℝ => ∑ i : Fin n, X i)
    rw [h, hvar_sum]
    field_simp [hn0]
  have hmean_sq : ∫ X : Fin n → ℝ, (sampleMean n X) ^ 2 ∂μ =
      (6 * p.val) ^ 2 + (n : ℝ)⁻¹ * (6 * p.val * (1 - p.val)) := by
    have h := ProbabilityTheory.variance_eq_sub (μ := μ)
      (X := fun X : Fin n → ℝ => sampleMean n X) hmem_mean
    simp only [Pi.pow_apply] at h
    rw [hvar_sampleMean, hmean_sample] at h
    linarith
  have hsum_sq_int : Integrable
      (fun X : Fin n → ℝ => ∑ i : Fin n, (X i) ^ 2) μ := by
    classical
    have aux : ∀ s : Finset (Fin n),
        Integrable (fun X : Fin n → ℝ => ∑ i ∈ s, (X i) ^ 2) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (MeasureTheory.integrable_const (μ := μ) (0 : ℝ))
      | insert a s ha ih =>
          have heq : (fun X : Fin n → ℝ => ∑ i ∈ insert a s, (X i) ^ 2) =
              fun X => (X a) ^ 2 + ∑ i ∈ s, (X i) ^ 2 := by
            funext X
            rw [Finset.sum_insert ha]
          rw [heq]
          exact (hcoord_sq_int a).add ih
    simpa using aux Finset.univ
  have hsum_sq : ∫ X : Fin n → ℝ, (∑ i : Fin n, (X i) ^ 2) ∂μ =
      (n : ℝ) * (6 * p.val + 30 * p.val ^ 2) := by
    rw [MeasureTheory.integral_finsetSum (Finset.univ)
      (f := fun i : Fin n => fun X : Fin n → ℝ => (X i) ^ 2)
      (fun i _ => hcoord_sq_int i)]
    simp only [hcoord_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_point : ∀ X : Fin n → ℝ,
      sampleVariance n X = ((n : ℝ) - 1)⁻¹ *
        ((∑ i : Fin n, (X i) ^ 2) - (n : ℝ) * (sampleMean n X) ^ 2) := by
    intro X
    rw [sampleVariance, sum_sq_sub_sampleMean hn X]
  have hvar_int : ∫ X : Fin n → ℝ, sampleVariance n X ∂μ =
      6 * p.val * (1 - p.val) := by
    have hpoint : (fun X : Fin n → ℝ => sampleVariance n X) =
        fun X : Fin n → ℝ => ((n : ℝ) - 1)⁻¹ *
          ((∑ i : Fin n, (X i) ^ 2) - (n : ℝ) * (sampleMean n X) ^ 2) := by
      funext X
      rw [hvar_point X]
    rw [hpoint, MeasureTheory.integral_const_mul]
    have hint_mean_sq : Integrable (fun X : Fin n → ℝ => (sampleMean n X) ^ 2) μ :=
      hmem_mean.integrable_sq
    have hint_mean_sq_mul : Integrable
        (fun X : Fin n → ℝ => (n : ℝ) * (sampleMean n X) ^ 2) μ :=
      hint_mean_sq.const_mul (n : ℝ)
    rw [MeasureTheory.integral_sub hsum_sq_int hint_mean_sq_mul,
      MeasureTheory.integral_const_mul]
    rw [hsum_sq, hmean_sq]
    field_simp [hn1]
    ring
  have hint_mean : Integrable (fun X : Fin n → ℝ => sampleMean n X) μ :=
    hmem_mean.integrable (by norm_num)
  have hint_var : Integrable (fun X : Fin n → ℝ => sampleVariance n X) μ := by
    have hint_mean_sq : Integrable (fun X : Fin n → ℝ => (sampleMean n X) ^ 2) μ :=
      hmem_mean.integrable_sq
    have hbase : Integrable (fun X : Fin n → ℝ =>
        ((n : ℝ) - 1)⁻¹ *
          ((∑ i : Fin n, (X i) ^ 2) - (n : ℝ) * (sampleMean n X) ^ 2)) μ :=
      (hsum_sq_int.sub (hint_mean_sq.const_mul (n : ℝ))).const_mul ((n : ℝ) - 1)⁻¹
    refine hbase.congr ?_
    filter_upwards with X
    rw [hvar_point X]
  have hint_kvar : Integrable (fun X : Fin n → ℝ => k * sampleVariance n X) μ :=
    hint_var.const_mul k
  have hint_combined :
      ∫ X : Fin n → ℝ, (sampleMean n X - k * sampleVariance n X) ∂μ =
        6 * p.val - k * (6 * p.val * (1 - p.val)) := by
    rw [MeasureTheory.integral_sub hint_mean hint_kvar,
      MeasureTheory.integral_const_mul, hmean_sample, hvar_int]
  rw [hint_combined]
  have hfactor : 6 * p.val * (1 - p.val) = 6 * p.val - 6 * p.val ^ 2 := by ring
  rw [hfactor]
  have hne : 6 * p.val - 6 * p.val ^ 2 ≠ 0 := by
    have hpos : 0 < p.val * (1 - p.val) := mul_pos hp0 (sub_pos.mpr hp1)
    nlinarith
  constructor
  · intro h
    have hmul : (k - 1) * (6 * p.val - 6 * p.val ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hk | hv
    · linarith
    · exact absurd hv hne
  · intro hk
    subst hk
    ring

end

end awesome_exams.ma212.final.y2022_fall.p2_8
