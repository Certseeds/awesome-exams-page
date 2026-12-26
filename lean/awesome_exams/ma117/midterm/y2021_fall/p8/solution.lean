module

public import awesome_exams.ma117.midterm.y2021_fall.p8.statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p8

open MeasureTheory Set

public section

theorem p8 : p8_stmt := by
  unfold p8_stmt
  let F : ℝ → ℝ := fun x => 1 + x + ∫ t in (0 : ℝ)..x, Real.cos ((x - t) ^ 2)
  change F 0 = 1 ∧ deriv F 0 = 2
  let G : ℝ → ℝ := fun x => 1 + x + ∫ u in (0 : ℝ)..x, Real.cos (u ^ 2)
  have hsub : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, Real.cos ((x - t) ^ 2)) =
      ∫ u in (0 : ℝ)..x, Real.cos (u ^ 2) := by
    intro x
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ => Real.cos (u ^ 2)) (a := (0 : ℝ)) (b := x) (d := x)
    simpa only [sub_self, sub_zero] using h
  have hFG : F = G := by
    funext x
    simp only [F, G, hsub x]
  have hF0 : F 0 = 1 := by
    rw [hFG]
    simp [G]
  have hterm : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    convert h using 1
    · ext y
      simp
    · norm_num
  have hcont : Continuous (fun u : ℝ => Real.cos (u ^ 2)) := by fun_prop
  have hint : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.cos (t ^ 2)) 1 0 := by
    have h := (hcont.integral_hasStrictDerivAt (0 : ℝ) (0 : ℝ)).hasDerivAt
    convert h using 1
    norm_num [Real.cos_zero]
  have hGderiv : HasDerivAt G 2 0 := by
    have h := hterm.add hint
    convert h using 1
    norm_num
  have hderivF : deriv F 0 = 2 := by
    rw [hFG]
    exact hGderiv.deriv
  exact ⟨hF0, hderivF⟩

end

end awesome_exams.ma117.midterm.y2021_fall.p8
