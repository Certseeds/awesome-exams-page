module

public import awesome_exams.ma117.midterm.y2020_fall.p9.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Filter Topology Set
namespace awesome_exams.ma117.midterm.y2020_fall.p9

public section

theorem p9 : p9_stmt := by
  unfold p9_stmt
  intro f hf
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hint_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hf.integrableOn_Icc
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := f) (a := (0 : ℝ)) (b := 1)
      (μ := volume)
      (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hint_Icc)
    simpa [F, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hFderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x hx
    have hcont : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hint : IntervalIntegrable f volume (0 : ℝ) x := by
      refine ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hx.1) ?_
      exact hf.mono (fun y hy => ⟨hy.1, le_trans hy.2 (le_of_lt hx.2)⟩)
    have hstrong : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      ⟨Set.Icc (0 : ℝ) 1, Icc_mem_nhds hx.1 hx.2, hf.aestronglyMeasurable measurableSet_Icc⟩
    have h := intervalIntegral.integral_hasDerivAt_right hint hstrong hcont
    simpa [F] using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f (by norm_num : (0 : ℝ) < 1)
    hFcont hFderiv
  refine ⟨c, hc, ?_⟩
  simpa [F] using hslope

end

end awesome_exams.ma117.midterm.y2020_fall.p9
