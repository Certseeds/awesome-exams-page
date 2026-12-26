module

public import awesome_exams.ma102a.midterm.y2025_spring.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2025_spring.p5

open scoped Real

public section

set_option linter.dupNamespace false in
theorem p5_1 : p5_1_stmt := by
  intro a b c θ φ
  have hθ1 : HasDerivAt (fun t : ℝ => a * Real.sin t * Real.cos φ)
      (a * Real.cos θ * Real.cos φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul a).mul_const (Real.cos φ)
  have hθ2 : HasDerivAt (fun t : ℝ => b * Real.sin t * Real.sin φ)
      (b * Real.cos θ * Real.sin φ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul b).mul_const (Real.sin φ)
  have hθ3 : HasDerivAt (fun t : ℝ => c * Real.cos t)
      (-(c * Real.sin θ)) θ := by
    convert (Real.hasDerivAt_cos θ).const_mul c using 1
    ring
  have hderθ : deriv (fun t => rEll a b c t φ) θ = rTheta a b c θ φ := by
    have h := (hθ1.prodMk (hθ2.prodMk hθ3)).deriv
    exact h
  have hφ1 : HasDerivAt (fun t : ℝ => a * Real.sin θ * Real.cos t)
      (-(a * Real.sin θ * Real.sin φ)) φ := by
    convert (Real.hasDerivAt_cos φ).const_mul (a * Real.sin θ) using 1
    ring
  have hφ2 : HasDerivAt (fun t : ℝ => b * Real.sin θ * Real.sin t)
      (b * Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (b * Real.sin θ)
  have hφ3 : HasDerivAt (fun _ : ℝ => c * Real.cos θ) (0 : ℝ) φ :=
    hasDerivAt_const φ (c * Real.cos θ)
  have hderφ : deriv (fun t => rEll a b c θ t) φ = rPhi a b c θ φ := by
    have h := (hφ1.prodMk (hφ2.prodMk hφ3)).deriv
    simpa only [rEll, rPhi] using h
  refine ⟨hderθ, hderφ, ?_, ?_, ?_⟩
  · simp only [dot3, rTheta]
    ring
  · simp only [dot3, rTheta, rPhi]
    ring
  · simp only [dot3, rPhi]
    ring

set_option linter.dupNamespace false in
theorem p5_2 : p5_2_stmt := by
  intro a b c ha hb hc
  have ha' : a ≠ 0 := ne_of_gt ha
  have hb' : b ≠ 0 := ne_of_gt hb
  have hc' : c ≠ 0 := ne_of_gt hc
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hP : rEll a b c (Real.pi / 4) (Real.pi / 4) =
      (a / 2, b / 2, c * Real.sqrt 2 / 2) := by
    simp only [rEll, Real.sin_pi_div_four, Real.cos_pi_div_four]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination (a / 4) * hs
    · linear_combination (b / 4) * hs
    · ring
  refine ⟨hP, ?_, ?_⟩
  · simp only [implicitEllipsoid, Set.mem_ofPred_eq]
    simp only [div_pow, mul_pow, hsq]
    field_simp
    ring
  · ext q
    simp only [gradTangentPlane, Set.mem_ofPred_eq]
    have hLHS : (a / 2 / a ^ 2) * (q.1 - a / 2) +
        (b / 2 / b ^ 2) * (q.2.1 - b / 2) +
        (c * Real.sqrt 2 / 2 / c ^ 2) * (q.2.2 - c * Real.sqrt 2 / 2) =
        (q.1 / a + q.2.1 / b + Real.sqrt 2 * q.2.2 / c - 2) / 2 := by
      field_simp
      ring_nf
      rw [hsq]
      ring
    rw [hLHS]
    constructor <;> intro h <;> linarith

set_option linter.dupNamespace false in
theorem p5 : p5_stmt := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p5
