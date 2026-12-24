module

public import awesome_exams.ma212.final.y2019_spring.p2_1.statement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2019_spring.p2_1

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

public section

private lemma normal11_isProbability : IsProbabilityMeasure normal11 := by
  unfold normal11
  infer_instance

private lemma normal11_sfinite : SFinite normal11 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  infer_instance

private lemma normalPair11_isProbability : IsProbabilityMeasure normalPair11 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  unfold normalPair11
  infer_instance

private lemma normal11_integral_sq : ∫ x : ℝ, x ^ 2 ∂normal11 = 2 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  have hmem : MemLp (id : ℝ → ℝ) 2 normal11 := by
    unfold normal11
    simpa using ProbabilityTheory.memLp_id_gaussianReal
      (μ := (1 : ℝ)) (v := (1 : ℝ≥0)) (p := (2 : ℝ≥0))
  have hvar := ProbabilityTheory.variance_eq_sub (μ := normal11) (X := id) hmem
  have hv : ProbabilityTheory.variance id normal11 = 1 := by
    unfold normal11
    simpa using ProbabilityTheory.variance_id_gaussianReal (μ := (1 : ℝ)) (v := (1 : ℝ≥0))
  have hi : ∫ x : ℝ, x ∂normal11 = 1 := by
    unfold normal11
    exact ProbabilityTheory.integral_id_gaussianReal
  rw [hv] at hvar
  simp only [id_eq, Pi.pow_apply, one_pow] at hvar
  rw [hi] at hvar
  linarith

private lemma integral_productXY : ∫ p : ℝ × ℝ, productXY p ∂normalPair11 = 1 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  haveI : SFinite normal11 := normal11_sfinite
  unfold productXY normalPair11
  rw [MeasureTheory.integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  simp [normal11, ProbabilityTheory.integral_id_gaussianReal]

private lemma integral_productXY_sq :
    ∫ p : ℝ × ℝ, productXY p ^ 2 ∂normalPair11 = 4 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  haveI : SFinite normal11 := normal11_sfinite
  have hfun : (fun p : ℝ × ℝ => productXY p ^ 2) =
      fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2 := by
    ext p
    unfold productXY
    ring
  rw [hfun]
  unfold normalPair11
  rw [MeasureTheory.integral_prod_mul (fun x : ℝ => x ^ 2) (fun y : ℝ => y ^ 2)]
  rw [normal11_integral_sq]
  norm_num

private lemma memLp_productXY : MemLp productXY (2 : ℝ≥0∞) normalPair11 := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  haveI : SFinite normal11 := normal11_sfinite
  haveI : ENNReal.HolderTriple (4 : ℝ≥0∞) (4 : ℝ≥0∞) (2 : ℝ≥0∞) := by
    refine ⟨?_⟩
    have h : ((4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by norm_num
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
    simpa [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] using hc
  have hX4 : MemLp (fun p : ℝ × ℝ => p.1) (4 : ℝ≥0∞) normalPair11 := by
    have h : MemLp id (4 : ℝ≥0∞) normal11 := by
      unfold normal11
      simpa using ProbabilityTheory.memLp_id_gaussianReal
        (μ := (1 : ℝ)) (v := (1 : ℝ≥0)) (p := (4 : ℝ≥0))
    unfold normalPair11
    exact h.comp_fst normal11
  have hY4 : MemLp (fun p : ℝ × ℝ => p.2) (4 : ℝ≥0∞) normalPair11 := by
    have h : MemLp id (4 : ℝ≥0∞) normal11 := by
      unfold normal11
      simpa using ProbabilityTheory.memLp_id_gaussianReal
        (μ := (1 : ℝ)) (v := (1 : ℝ≥0)) (p := (4 : ℝ≥0))
    unfold normalPair11
    exact h.comp_snd normal11
  have hmul : MemLp (fun p : ℝ × ℝ => p.1 * p.2) (2 : ℝ≥0∞) normalPair11 :=
    hX4.mul hY4
  change MemLp (fun p : ℝ × ℝ => p.1 * p.2) (2 : ℝ≥0∞) normalPair11
  exact hmul

theorem p2_1 : p2_1_stmt := by
  haveI : IsProbabilityMeasure normal11 := normal11_isProbability
  haveI : IsProbabilityMeasure normalPair11 := normalPair11_isProbability
  have hmem : MemLp productXY (2 : ℝ≥0∞) normalPair11 := memLp_productXY
  have hvar := ProbabilityTheory.variance_eq_sub (μ := normalPair11) (X := productXY) hmem
  change ProbabilityTheory.variance productXY normalPair11 = 3
  rw [hvar]
  change (∫ p : ℝ × ℝ, productXY p ^ 2 ∂normalPair11) -
    (∫ p : ℝ × ℝ, productXY p ∂normalPair11) ^ 2 = 3
  rw [integral_productXY_sq, integral_productXY]
  norm_num

end

end awesome_exams.ma212.final.y2019_spring.p2_1
