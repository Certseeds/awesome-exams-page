module

public import awesome_exams.ma212.final.y2020_spring.p2_9.statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false

namespace awesome_exams.ma212.final.y2020_spring.p2_9

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma hdens29 :
    (fun x : ℝ => ENNReal.ofReal (uniformDensity29 x)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 2)) := by
  funext x
  unfold uniformDensity29
  by_cases hx : (-1 : ℝ) ≤ x ∧ x ≤ 1
  · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := hx
    simp [hx, hmem]
  · have hnot : x ∉ Set.Icc (-1 : ℝ) 1 := by simpa [Set.mem_Icc] using hx
    simp [hx, hnot]

private lemma uniformMeasure29_eq :
    uniformMeasure29 = ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  unfold uniformMeasure29
  rw [hdens29]
  rw [withDensity_indicator measurableSet_Icc]
  rw [withDensity_const]

private lemma isProb_uniform29 : IsProbabilityMeasure uniformMeasure29 := by
  constructor
  rw [uniformMeasure29_eq]
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ]
  rw [Set.univ_inter, Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma integral_restrict_Icc_eq_interval (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1))) =
      ∫ x : ℝ in (-1 : ℝ)..1, f x := by
  calc
    (∫ x : ℝ, f x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)))
        = ∫ x : ℝ in Set.Icc (-1 : ℝ) 1, f x := rfl
    _ = ∫ x : ℝ in Set.Ioo (-1 : ℝ) 1, f x :=
      MeasureTheory.integral_Icc_eq_integral_Ioo
    _ = ∫ x : ℝ in Set.Ioc (-1 : ℝ) 1, f x :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    _ = ∫ x : ℝ in (-1 : ℝ)..1, f x :=
      (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm

private lemma integral_id_uniform29 :
    ∫ x : ℝ, x ∂uniformMeasure29 = 0 := by
  rw [uniformMeasure29_eq]
  rw [integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [smul_eq_mul]
  rw [integral_restrict_Icc_eq_interval (fun x => x)]
  rw [show (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) by funext x; ring]
  rw [integral_pow 1]
  norm_num

private lemma integral_sq_uniform29 :
    ∫ x : ℝ, x ^ 2 ∂uniformMeasure29 = 1 / 3 := by
  rw [uniformMeasure29_eq]
  rw [integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [smul_eq_mul]
  rw [integral_restrict_Icc_eq_interval (fun x => x ^ 2)]
  rw [integral_pow 2]
  norm_num

private lemma memLp_id_uniform29 :
    MemLp (fun x : ℝ => x) 2 uniformMeasure29 := by
  haveI : IsProbabilityMeasure uniformMeasure29 := isProb_uniform29
  apply MemLp.of_bound (by fun_prop) (1 : ℝ)
  rw [MeasureTheory.ae_iff]
  rw [uniformMeasure29_eq, smul_apply]
  rw [Measure.restrict_apply (by measurability)]
  have hempty : {x : ℝ | ¬ ‖x‖ ≤ 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc] at hx
    have habs : |x| ≤ 1 := abs_le.mpr ⟨hx.2.1, hx.2.2⟩
    exact hx.1 (by simpa [Real.norm_eq_abs] using habs)
  rw [hempty, measure_empty, smul_zero]

private lemma variance_id_uniform29 :
    variance (fun x : ℝ => x) uniformMeasure29 = 1 / 3 := by
  haveI : IsProbabilityMeasure uniformMeasure29 := isProb_uniform29
  have hmem : MemLp (fun x : ℝ => x) 2 uniformMeasure29 := memLp_id_uniform29
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_id_uniform29, integral_sq_uniform29]
  norm_num

theorem p2_9 : p2_9_stmt := by
  haveI : IsProbabilityMeasure uniformMeasure29 := isProb_uniform29
  refine ⟨isProb_uniform29, ?_⟩
  unfold sampleMean29
  rw [variance_const_mul]
  rw [variance_const_mul]
  have hvsum : variance (fun x : Fin 20 → ℝ => ∑ i : Fin 20, x i) productUniform29 =
      ∑ i : Fin 20, (1 / 3) := by
    have h := variance_sum_pi (μ := fun _ : Fin 20 => uniformMeasure29)
      (X := fun _ : Fin 20 => (fun x : ℝ => x))
      (fun _ => memLp_id_uniform29)
    rw [show (∑ i : Fin 20, (fun ω : Fin 20 → ℝ => ω i)) =
        (fun x : Fin 20 → ℝ => ∑ i : Fin 20, x i) from by funext x; simp] at h
    rw [show (Measure.pi (fun _ : Fin 20 => uniformMeasure29)) = productUniform29 from rfl] at h
    simpa [variance_id_uniform29] using h
  rw [hvsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_9
