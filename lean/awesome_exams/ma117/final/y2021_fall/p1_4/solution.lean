module

public import awesome_exams.ma117.final.y2021_fall.p1_4.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p1_4

open MeasureTheory Filter
open scoped Topology

public section

theorem p1_4 : p1_4_stmt := by
  intro f hf hident
  have hf_eq : ∀ x : ℝ, f x = 2 * x ^ 3 := by
    intro x
    have hint : IntervalIntegrable f volume 0 x := (hf.intervalIntegrable 0 x)
    have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      hf.stronglyMeasurableAtFilter volume (𝓝 x)
    have hderiv_int : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right hint hmeas (hf.continuousAt)
    have hderiv_rhs : HasDerivAt (fun u : ℝ => u ^ 4 / 2) (2 * x ^ 3) x := by
      have h := (hasDerivAt_pow 4 x).div_const 2
      convert h using 1
      ring
    have hfun : (fun u : ℝ => ∫ t in (0 : ℝ)..u, f t) = fun u : ℝ => u ^ 4 / 2 :=
      funext hident
    have e1 := hderiv_int.deriv
    rw [hfun] at e1
    rw [hderiv_rhs.deriv] at e1
    exact e1.symm
  rw [intervalIntegral.integral_congr (f := integrand1_4 f)
    (g := fun x : ℝ => 2 * x) (by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at hx
      have hx0 : 0 ≤ x := hx.1
      unfold integrand1_4
      change (1 / Real.sqrt x) * f (Real.sqrt x) = 2 * x
      rw [hf_eq (Real.sqrt x)]
      rcases eq_or_lt_of_le hx0 with h0 | hpos
      · have : x = 0 := h0.symm
        subst this
        simp
      · have hsne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
        have h3 : Real.sqrt x ^ 3 = x * Real.sqrt x := by
          calc Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x := by ring
            _ = x * Real.sqrt x := by rw [hs]
        rw [h3]
        field_simp [hsne])]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

end

end awesome_exams.ma117.final.y2021_fall.p1_4
