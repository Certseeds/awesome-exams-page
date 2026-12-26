module

public import awesome_exams.ma102a.midterm.y2023_spring.p2_1.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p2_1

@[expose] public section

set_option linter.dupNamespace false in
theorem p2_1 : p2_1_stmt := by
  intro θ φ
  have hpos : (0 : ℝ) < 1 + Real.sin θ ^ 2 * Real.cos φ ^ 2 := by positivity
  have hne : (1 + Real.sin θ ^ 2 * Real.cos φ ^ 2) ≠ 0 := ne_of_gt hpos
  constructor
  · have hlog :=
      ((Real.hasDerivAt_sin θ).pow 2 |>.mul_const (Real.cos φ ^ 2)).const_add 1 |>.log hne
    have hexp := ((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).exp
    have hsin := (Real.hasDerivAt_cos θ).sin
    have hsum : HasDerivAt
        (fun u : ℝ =>
          Real.log (1 + Real.sin u ^ 2 * Real.cos φ ^ 2) +
            Real.exp (Real.sin u * Real.sin φ) + Real.sin (Real.cos u))
        ((2 * Real.sin θ ^ (2 - 1) * Real.cos θ * Real.cos φ ^ 2) /
            (1 + Real.sin θ ^ 2 * Real.cos φ ^ 2) +
          Real.exp (Real.sin θ * Real.sin φ) * (Real.cos θ * Real.sin φ) +
          Real.cos (Real.cos θ) * -Real.sin θ) θ :=
      (hlog.add hexp).add hsin
    change HasDerivAt (fun u : ℝ => h (u, φ)) _ θ
    unfold h
    apply hsum.congr_deriv
    rw [Real.sin_two_mul]
    field_simp
    ring
  · have hpos' : (0 : ℝ) < 1 + Real.cos φ ^ 2 * Real.sin θ ^ 2 := by positivity
    have hlog :=
      ((Real.hasDerivAt_cos φ).pow 2 |>.mul_const (Real.sin θ ^ 2)).const_add 1
        |>.log (ne_of_gt hpos')
    have hexp := ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).exp
    have hadd := (hlog.add hexp).add_const (Real.sin (Real.cos θ))
    have hsum : HasDerivAt
        (fun v : ℝ =>
          Real.log (1 + Real.sin θ ^ 2 * Real.cos v ^ 2) +
            Real.exp (Real.sin θ * Real.sin v) + Real.sin (Real.cos θ))
        ((2 * Real.cos φ ^ (2 - 1) * -Real.sin φ * Real.sin θ ^ 2) /
            (1 + Real.sin θ ^ 2 * Real.cos φ ^ 2) +
          Real.exp (Real.sin θ * Real.sin φ) * (Real.sin θ * Real.cos φ)) φ := by
      convert hadd using 1
      · funext v
        simp only [Pi.add_apply, Pi.pow_apply]
        ring_nf
      · simp only [Pi.pow_apply]
        ring_nf
    change HasDerivAt (fun v : ℝ => h (θ, v)) _ φ
    unfold h
    apply hsum.congr_deriv
    rw [Real.sin_two_mul]
    field_simp
    ring

end

end awesome_exams.ma102a.midterm.y2023_spring.p2_1
