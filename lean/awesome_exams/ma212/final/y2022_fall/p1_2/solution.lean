module

public import awesome_exams.ma212.final.y2022_fall.p1_2.statement
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

theorem p1_2 : p1_2_stmt := by
  change ∫ z : ℝ, ((1 : ℝ) + z + z ^ 2 + z ^ 3) ∂
      ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) = 2
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
  change ∫ z : ℝ, ((1 : ℝ) + z + z ^ 2 + z ^ 3) ∂μ = 2
  haveI : IsProbabilityMeasure μ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have hz : ∫ z : ℝ, z ∂μ = 0 := by
    have h := ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa [μ] using h
  have hmem2 : MemLp (fun z : ℝ => z) 2 μ := by
    have h := ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2
    change MemLp id 2 μ
    exact h
  have hvar : ProbabilityTheory.variance (fun z : ℝ => z) μ = 1 := by
    have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa [μ] using h
  have hz2 : ∫ z : ℝ, z ^ 2 ∂μ = 1 := by
    have hsub := ProbabilityTheory.variance_eq_sub (μ := μ)
      (X := fun z : ℝ => z) hmem2
    simp only [Pi.pow_apply] at hsub
    rw [hz] at hsub
    norm_num at hsub
    linarith
  have hnegmap : μ.map (fun z : ℝ => -z) = μ := by
    have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa [μ] using h
  have hmapint := MeasureTheory.integral_map (μ := μ) (φ := fun z : ℝ => -z)
    (f := fun z : ℝ => z ^ 3) (by fun_prop) (by fun_prop)
  rw [hnegmap] at hmapint
  have hnegint : ∫ z : ℝ, (-z) ^ 3 ∂μ = -∫ z : ℝ, z ^ 3 ∂μ := by
    calc ∫ z : ℝ, (-z) ^ 3 ∂μ = ∫ z : ℝ, -(z ^ 3) ∂μ := by
          congr with z
          ring
      _ = -∫ z : ℝ, z ^ 3 ∂μ := MeasureTheory.integral_neg _
  have hz3 : ∫ z : ℝ, z ^ 3 ∂μ = 0 := by
    have h : ∫ z : ℝ, z ^ 3 ∂μ = -∫ z : ℝ, z ^ 3 ∂μ := hmapint.trans hnegint
    linarith
  have h1 : ∫ z : ℝ, (1 : ℝ) ∂μ = 1 := by simp
  have int0 : Integrable (fun z : ℝ => (1 : ℝ)) μ := integrable_const 1
  have int1 : Integrable (fun z : ℝ => z) μ := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1).integrable
      (by norm_num)
    change Integrable id μ at h
    exact h
  have int2 : Integrable (fun z : ℝ => z ^ 2) μ := by
    have h := hmem2.integrable_sq
    simpa only [id_eq] using h
  have int3 : Integrable (fun z : ℝ => z ^ 3) μ := by
    have hnorm3 : Integrable (fun z : ℝ => ‖z‖ ^ 3) μ := by
      have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 3).integrable_norm_pow
        (by norm_num)
      change Integrable (fun z : ℝ => ‖id z‖ ^ 3) μ at h
      simpa only [id_eq] using h
    refine (integrable_norm_iff (μ := μ) (f := fun z : ℝ => z ^ 3) ?_).mp ?_
    · fun_prop
    · refine hnorm3.congr ?_
      filter_upwards with z
      simp only [Real.norm_eq_abs, abs_pow]
  have int1add : Integrable (fun z : ℝ => (1 : ℝ) + z) μ := int0.add int1
  have int12 : Integrable (fun z : ℝ => (1 : ℝ) + z + z ^ 2) μ := int1add.add int2
  have int123 : Integrable (fun z : ℝ => (1 : ℝ) + z + z ^ 2 + z ^ 3) μ := int12.add int3
  calc ∫ z : ℝ, ((1 : ℝ) + z + z ^ 2 + z ^ 3) ∂μ
      = ∫ z : ℝ, ((1 : ℝ) + z + z ^ 2) ∂μ + ∫ z : ℝ, z ^ 3 ∂μ := by
        rw [MeasureTheory.integral_add int12 int3]
    _ = (∫ z : ℝ, ((1 : ℝ) + z) ∂μ + ∫ z : ℝ, z ^ 2 ∂μ) + ∫ z : ℝ, z ^ 3 ∂μ := by
        rw [MeasureTheory.integral_add int1add int2]
    _ = ((∫ z : ℝ, (1 : ℝ) ∂μ + ∫ z : ℝ, z ∂μ) + ∫ z : ℝ, z ^ 2 ∂μ) +
          ∫ z : ℝ, z ^ 3 ∂μ := by
        rw [MeasureTheory.integral_add int0 int1]
    _ = 2 := by
        rw [h1, hz, hz2, hz3]
        norm_num

end

end awesome_exams.ma212.final.y2022_fall.p1_2
