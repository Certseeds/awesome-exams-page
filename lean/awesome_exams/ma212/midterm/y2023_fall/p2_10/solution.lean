module

public import awesome_exams.ma212.midterm.y2023_fall.p2_10.statement
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.UniformSpace.Uniformizable

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_10

open MeasureTheory Filter
open scoped Topology

@[expose] public section

private lemma expMeasure_prob (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure hr

private lemma expMeasure_real_Iic (r : ℝ) (hr : 0 < r) (z : ℝ) (hz : 0 ≤ z) :
    (ProbabilityTheory.expMeasure r).real (Set.Iic z) = 1 - Real.exp (-(r * z)) := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) := expMeasure_prob r hr
  rw [← ProbabilityTheory.cdf_eq_real]
  rw [ProbabilityTheory.cdf_expMeasure_eq hr z]
  simp [hz]

private lemma cdfZ210_eq_prod (z : ℝ) :
    cdfZ210 z = (ProbabilityTheory.expMeasure 1).real (Set.Iic z) *
      (ProbabilityTheory.expMeasure 2).real (Set.Iic z) := by
  unfold cdfZ210
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    expMeasure_prob 1 (by norm_num)
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
    expMeasure_prob 2 (by norm_num)
  have hset : {p : ℝ × ℝ | zMax210 p ≤ z} = Set.Iic z ×ˢ Set.Iic z := by
    ext p
    simp [zMax210, max_le_iff, Prod.le_def]
  unfold pairExp210
  rw [hset, measureReal_prod_prod]

private lemma cdfZ210_eq_zero_of_neg (z : ℝ) (hz : z < 0) : cdfZ210 z = 0 := by
  rw [cdfZ210_eq_prod z]
  have h1 : (ProbabilityTheory.expMeasure 1).real (Set.Iic z) = 0 := by
    haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      expMeasure_prob 1 (by norm_num)
    rw [← ProbabilityTheory.cdf_eq_real]
    rw [ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1) z]
    simp [not_le.mpr hz]
  have h2 : (ProbabilityTheory.expMeasure 2).real (Set.Iic z) = 0 := by
    haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
      expMeasure_prob 2 (by norm_num)
    rw [← ProbabilityTheory.cdf_eq_real]
    rw [ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2) z]
    simp [not_le.mpr hz]
  rw [h1, h2, mul_zero]

private lemma cdfZ210_eq_formula (z : ℝ) (hz : 0 ≤ z) :
    cdfZ210 z = (1 - Real.exp (-z)) * (1 - Real.exp (-(2 * z))) := by
  rw [cdfZ210_eq_prod z]
  rw [expMeasure_real_Iic 1 (by norm_num) z hz,
    expMeasure_real_Iic 2 (by norm_num) z hz]
  simp

private lemma hasDerivAt_one_sub_exp_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-(r * t)))
      (r * Real.exp (-(r * x))) x := by
  have h := ProbabilityTheory.hasDerivAt_neg_exp_mul_exp (r := r) (x := x)
  have h2 := (hasDerivAt_const x (1 : ℝ)).add h
  have hfeq : (fun t : ℝ => 1 + (-Real.exp (-(r * t)))) =
      (fun _ : ℝ => (1 : ℝ)) + (fun a : ℝ => -Real.exp (-(r * a))) := by
    funext t
    rfl
  rw [← hfeq] at h2
  simpa [sub_eq_add_neg] using h2

private lemma hasDerivAt_H (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t))))
      (densityZ210 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using hasDerivAt_one_sub_exp_mul 1 x
  have h2 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(2 * t)))
      (2 * Real.exp (-(2 * x))) x := hasDerivAt_one_sub_exp_mul 2 x
  have h := h1.mul h2
  have hderiv : Real.exp (-x) * (1 - Real.exp (-(2 * x))) +
      (1 - Real.exp (-x)) * (2 * Real.exp (-(2 * x))) = densityZ210 x := by
    have hexp3 : Real.exp (-(3 * x)) = Real.exp (-x) * Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold densityZ210
    rw [hexp3]
    ring
  rw [hderiv] at h
  have hfeq : (fun t : ℝ => (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t)))) =
      (fun t : ℝ => 1 - Real.exp (-t)) * (fun t : ℝ => 1 - Real.exp (-(2 * t))) := by
    funext t
    rfl
  rw [← hfeq] at h
  exact h

theorem p2_10 : p2_10_stmt := by
  have hprob : IsProbabilityMeasure pairExp210 := by
    haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      expMeasure_prob 1 (by norm_num)
    haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 2) :=
      expMeasure_prob 2 (by norm_num)
    unfold pairExp210
    infer_instance
  refine ⟨hprob, ?_, ?_⟩
  · intro z hz
    exact cdfZ210_eq_formula z hz
  · intro z hz
    rcases lt_or_eq_of_le hz with hzpos | hz0
    · have hH := hasDerivAt_H z
      have hEq : (fun t : ℝ => cdfZ210 t) =ᶠ[𝓝 z]
          (fun t : ℝ => (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t)))) := by
        filter_upwards [Ioi_mem_nhds hzpos] with t ht
        exact cdfZ210_eq_formula t (le_of_lt ht)
      exact hH.congr_of_eventuallyEq hEq
    · subst hz0
      have hH0 : densityZ210 (0 : ℝ) = 0 := by
        unfold densityZ210
        norm_num
      have hH := hasDerivAt_H (0 : ℝ)
      rw [hH0] at hH
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      rw [hH0]
      constructor
      · have hleft : (fun x : ℝ => slope cdfZ210 0 x) =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hfx : cdfZ210 x = 0 := cdfZ210_eq_zero_of_neg x hx
          have hf0 : cdfZ210 0 = 0 := by
            rw [cdfZ210_eq_formula 0 le_rfl]
            norm_num
          rw [slope_def_field, hfx, hf0]
          simp
        exact tendsto_const_nhds.congr' hleft.symm
      · have hright : (fun x : ℝ => slope cdfZ210 0 x) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun x : ℝ => slope (fun t : ℝ => (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t)))) 0 x) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hfx : cdfZ210 x = (1 - Real.exp (-x)) * (1 - Real.exp (-(2 * x))) :=
            cdfZ210_eq_formula x (le_of_lt hx)
          have hf0 : cdfZ210 0 = (1 - Real.exp (-(0 : ℝ))) * (1 - Real.exp (-(2 * (0 : ℝ)))) := by
            rw [cdfZ210_eq_formula 0 le_rfl]
          rw [slope_def_field, slope_def_field, hfx, hf0]
        have htend : Tendsto (fun x : ℝ => slope (fun t : ℝ => (1 - Real.exp (-t)) * (1 - Real.exp (-(2 * t)))) 0 x)
            (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          exact hH.tendsto_slope.mono_left (nhdsWithin_mono 0 (by
            intro x hx
            exact ne_of_gt hx))
        exact htend.congr' hright.symm

end

end awesome_exams.ma212.midterm.y2023_fall.p2_10
