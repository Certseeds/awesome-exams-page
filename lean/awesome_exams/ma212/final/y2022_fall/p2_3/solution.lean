module

public import awesome_exams.ma212.final.y2022_fall.p2_3.statement
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

set_option linter.style.header false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p2_3

open MeasureTheory
open scoped NNReal ENNReal

public section

private lemma integral_exp_shift :
    ∫ x : ℝ, Real.exp (-(x - 1) ^ 2) = Real.sqrt Real.pi := by
  have h1 := integral_sub_right_eq_self (μ := volume)
    (f := fun x : ℝ => Real.exp (-x ^ 2)) 1
  have h2 := integral_gaussian (1 : ℝ)
  calc ∫ x : ℝ, Real.exp (-(x - 1) ^ 2)
      = ∫ x : ℝ, Real.exp (-x ^ 2) := by
        simpa using h1
    _ = Real.sqrt (Real.pi / 1) := by
        simpa using h2
    _ = Real.sqrt Real.pi := by norm_num

private lemma integrable_exp_shift :
    Integrable (fun x : ℝ => Real.exp (-(x - 1) ^ 2)) volume := by
  have h := (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).comp_sub_right (1 : ℝ)
  refine h.congr ?_
  filter_upwards with x
  congr 1
  ring

theorem p2_3 : p2_3_stmt := by
  intro A hA1
  have hlin : ∫⁻ x : ℝ, ENNReal.ofReal (pdf23 A x) = 1 := by
    have h := hA1
    rw [densityMeasure23, MeasureTheory.withDensity_apply _ MeasurableSet.univ] at h
    simpa using h
  have hApos : 0 < A := by
    by_contra hnot
    have hAneg : A ≤ 0 := le_of_not_gt hnot
    have hzero : ∫⁻ x : ℝ, ENNReal.ofReal (pdf23 A x) = 0 := by
      apply le_antisymm
      · calc ∫⁻ x : ℝ, ENNReal.ofReal (pdf23 A x)
            ≤ ∫⁻ _ : ℝ, (0 : ℝ≥0∞) := by
              apply lintegral_mono
              intro x
              change ENNReal.ofReal (pdf23 A x) ≤ (0 : ℝ≥0∞)
              have hp : pdf23 A x ≤ 0 := by
                unfold pdf23
                have hexp : 0 < Real.exp (-(x ^ 2) + 2 * x - 1) := Real.exp_pos _
                exact mul_nonpos_of_nonpos_of_nonneg hAneg hexp.le
              exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hp)
          _ = 0 := by simp
      · exact zero_le
    rw [hzero] at hlin
    exact zero_ne_one hlin
  have hlinA : ENNReal.ofReal (A * Real.sqrt Real.pi) = 1 := by
    have hstep : ∫⁻ x : ℝ, ENNReal.ofReal (pdf23 A x) =
        ENNReal.ofReal (A * Real.sqrt Real.pi) := by
      calc ∫⁻ x : ℝ, ENNReal.ofReal (pdf23 A x)
          = ∫⁻ x : ℝ,
              ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(x - 1) ^ 2)) := by
            apply lintegral_congr
            intro x
            unfold pdf23
            rw [show -(x ^ 2) + 2 * x - 1 = -(x - 1) ^ 2 by ring]
            rw [ENNReal.ofReal_mul hApos.le]
        _ = ENNReal.ofReal A * ∫⁻ x : ℝ,
              ENNReal.ofReal (Real.exp (-(x - 1) ^ 2)) := by
            rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal A * ENNReal.ofReal (Real.sqrt Real.pi) := by
            congr 1
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
            · rw [integral_exp_shift]
            · exact integrable_exp_shift
            · exact ae_of_all _ (fun x => (Real.exp_pos _).le)
        _ = ENNReal.ofReal (A * Real.sqrt Real.pi) := by
            rw [ENNReal.ofReal_mul hApos.le]
    rw [hstep] at hlin
    exact hlin
  have hprod : A * Real.sqrt Real.pi = 1 := by
    have h := congrArg ENNReal.toReal hlinA
    rw [ENNReal.toReal_ofReal (mul_nonneg hApos.le (Real.sqrt_nonneg _))] at h
    simpa using h
  have hA : A = (Real.sqrt Real.pi)⁻¹ := eq_inv_of_mul_eq_one_left hprod
  let v : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hv : v ≠ 0 := by
    intro h
    have hzero : (v : ℝ) = 0 := by rw [h]; rfl
    have hcoe : (v : ℝ) = 1 / 2 := rfl
    rw [hcoe] at hzero
    norm_num at hzero
  have hvco : (v : ℝ) = 1 / 2 := rfl
  have hfun : (fun x : ℝ => ENNReal.ofReal (pdf23 A x)) =
      ProbabilityTheory.gaussianPDF 1 v := by
    funext x
    rw [ProbabilityTheory.gaussianPDF, hA]
    change ENNReal.ofReal (pdf23 (Real.sqrt Real.pi)⁻¹ x) =
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 1 v x)
    congr 1
    unfold pdf23 ProbabilityTheory.gaussianPDFReal
    rw [hvco]
    have hsqrt : Real.sqrt (2 * Real.pi * (1 / 2 : ℝ)) = Real.sqrt Real.pi := by
      congr 1
      ring
    rw [hsqrt]
    have hexp : -(x ^ 2) + 2 * x - 1 = -(x - 1) ^ 2 := by ring
    have hden : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hexp, hden, div_one]
  have hmeas : densityMeasure23 A = ProbabilityTheory.gaussianReal 1 v := by
    rw [densityMeasure23, ProbabilityTheory.gaussianReal_of_var_ne_zero (μ := 1) hv]
    rw [← hfun]
  rw [hmeas]
  haveI : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 1 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 1 v
  have hvar : ProbabilityTheory.variance (fun x : ℝ => x) (ProbabilityTheory.gaussianReal 1 v) =
      1 / 2 := by
    have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 1) (v := v)
    rwa [hvco] at h
  have hmean : ∫ x : ℝ, x ∂ ProbabilityTheory.gaussianReal 1 v = 1 :=
    ProbabilityTheory.integral_id_gaussianReal
  have hmem : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 1 v) := by
    have h := ProbabilityTheory.memLp_id_gaussianReal (μ := 1) (v := v) 2
    change MemLp id 2 (ProbabilityTheory.gaussianReal 1 v)
    exact h
  have hsub := ProbabilityTheory.variance_eq_sub
    (μ := ProbabilityTheory.gaussianReal 1 v) (X := fun x : ℝ => x) hmem
  simp only [Pi.pow_apply] at hsub
  rw [hmean] at hsub
  norm_num at hsub
  linarith

end

end awesome_exams.ma212.final.y2022_fall.p2_3
