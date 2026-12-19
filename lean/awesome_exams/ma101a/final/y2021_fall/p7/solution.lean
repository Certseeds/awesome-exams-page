module

public import awesome_exams.ma101a.final.y2021_fall.p7.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p7

open Filter
open MeasureTheory
open scoped intervalIntegral Topology

public section

theorem p7 : p7_stmt := by
  intro a b f ha hb hcont hineq x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have h := hineq 0 le_rfl
    have hint0 : (∫ t in (0 : ℝ)..(0 : ℝ), f t) = 0 := by simp
    rw [hint0, mul_zero, add_zero] at h
    simpa [Real.exp_zero] using h
  · let H : ℝ → ℝ := fun y => a + b * ∫ t in (0 : ℝ)..y, f t
    have hcontI : ContinuousOn f (Set.Icc (0 : ℝ) x) := by
      apply hcont.mono
      intro y hy
      exact hy.1
    have hintx : IntervalIntegrable f volume (0 : ℝ) x :=
      hcontI.intervalIntegrable_of_Icc hxpos.le
    have hprim_cont : ContinuousOn (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t)
        (Set.Icc (0 : ℝ) x) := by
      have hmem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x := by
        rw [Set.uIcc_of_le hxpos.le]
        exact ⟨le_rfl, hxpos.le⟩
      have h := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hintx hmem
      simpa [Set.uIcc_of_le hxpos.le] using h
    have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) x) := by
      have h1 : ContinuousOn (fun _ : ℝ => a) (Set.Icc (0 : ℝ) x) := continuousOn_const
      have h2 : ContinuousOn (fun y : ℝ => b * ∫ t in (0 : ℝ)..y, f t)
          (Set.Icc (0 : ℝ) x) := hprim_cont.const_mul b
      have h := h1.add h2
      convert h using 1
    let K : ℝ → ℝ := fun y => Real.exp (-b * y) * H y
    have hKcont : ContinuousOn K (Set.Icc (0 : ℝ) x) := by
      have hExp : ContinuousOn (fun y : ℝ => Real.exp (-b * y)) (Set.Icc (0 : ℝ) x) := by
        fun_prop
      have h := hExp.mul hHcont
      convert h using 1
    have hKderiv : ∀ y ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt K (Real.exp (-b * y) * (b * f y - b * H y)) y := by
      intro y hy
      have hcont_at : ContinuousAt f y := hcont.continuousAt (Ici_mem_nhds hy.1)
      have hcontI_y : ContinuousOn f (Set.Icc (0 : ℝ) y) :=
        hcontI.mono (Set.Icc_subset_Icc le_rfl hy.2.le)
      have hinty : IntervalIntegrable f volume (0 : ℝ) y :=
        hcontI_y.intervalIntegrable_of_Icc hy.1.le
      have hmeas : StronglyMeasurableAtFilter f (𝓝 y) volume :=
        (hcontI.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy
      have hprim_deriv : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, f t) (f y) y :=
        intervalIntegral.integral_hasDerivAt_right hinty hmeas hcont_at
      have hHderiv : HasDerivAt H (b * f y) y := by
        have hc : HasDerivAt (fun _ : ℝ => a) 0 y := hasDerivAt_const y a
        have hb' := hprim_deriv.const_mul b
        have hsum := hc.add hb'
        convert hsum using 1
        ring
      have hlin : HasDerivAt (fun u : ℝ => -b * u) (-b) y := by
        convert (hasDerivAt_id' y).const_mul (-b) using 1
        ring
      have hExpDeriv : HasDerivAt (fun u : ℝ => Real.exp (-b * u))
          (Real.exp (-b * y) * (-b)) y := by
        convert hlin.exp using 1
      have hK := hExpDeriv.mul hHderiv
      convert hK using 1
      ring
    have hKderiv_nonpos : ∀ y ∈ Set.Ioo (0 : ℝ) x,
        deriv K y ≤ 0 := by
      intro y hy
      rw [(hKderiv y hy).deriv]
      have hfy : f y ≤ H y := by simpa [H] using hineq y hy.1.le
      have hdiff : b * f y - b * H y ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos (-b * y))) hdiff
    have hinter : interior (Set.Icc (0 : ℝ) x) = Set.Ioo (0 : ℝ) x := by
      rw [interior_Icc]
    have hAnti : AntitoneOn K (Set.Icc (0 : ℝ) x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) x) hKcont
      · rw [hinter]
        exact fun y hy => (hKderiv y hy).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [hinter] at hy
        exact hKderiv_nonpos y hy
    have hKle : K x ≤ K (0 : ℝ) :=
      hAnti (Set.left_mem_Icc.mpr hxpos.le) (Set.right_mem_Icc.mpr hxpos.le) hxpos.le
    have hK0 : K (0 : ℝ) = a := by
      simp [K, H]
    rw [hK0] at hKle
    have hfx : f x ≤ H x := by simpa [H] using hineq x hxpos.le
    have hHle : H x ≤ a * Real.exp (b * x) := by
      have hexp_pos : 0 < Real.exp (b * x) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hKle (le_of_lt hexp_pos)
      have heq : (Real.exp (-b * x) * H x) * Real.exp (b * x) = H x := by
        have h1 : (Real.exp (-b * x) * H x) * Real.exp (b * x) =
            Real.exp (-b * x) * Real.exp (b * x) * H x := by ring
        rw [h1, ← Real.exp_add]
        have hsum : -b * x + b * x = 0 := by ring
        rw [hsum, Real.exp_zero, one_mul]
      rw [heq] at hmul
      exact hmul
    exact le_trans hfx hHle

end

end awesome_exams.ma101a.final.y2021_fall.p7
