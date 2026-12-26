module

public import awesome_exams.ma102a.midterm.y2023_spring.p5.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p5

@[expose] public section

private lemma exp_t_eq_inv (t : ℝ) :
    Real.exp t = (Real.exp (-t))⁻¹ := by
  have h := Real.exp_neg (-t)
  rw [neg_neg] at h
  exact h

private lemma exp_two_mul_eq (t : ℝ) :
    Real.exp (2 * t) = (Real.exp (-t))⁻¹ ^ 2 := by
  rw [← exp_t_eq_inv t, sq, ← Real.exp_add]
  congr 1
  ring

private lemma exp_neg_sq_eq (t : ℝ) :
    Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma exp_neg_sq_mul_exp_two (t : ℝ) :
    Real.exp (-t) ^ 2 * Real.exp (2 * t) = 1 := by
  rw [exp_two_mul_eq]
  field_simp

private lemma tangent5_norm_sq (a b t : ℝ) :
    (tangent5 a b t).1 ^ 2 + (tangent5 a b t).2.1 ^ 2 + (tangent5 a b t).2.2 ^ 2 =
      2 * a ^ 2 * Real.exp (-2 * t) + b ^ 2 := by
  rw [exp_neg_sq_eq]
  have hcs := Real.cos_sq_add_sin_sq t
  simp only [tangent5]
  linear_combination (2 * a ^ 2 * Real.exp (-t) ^ 2) * hcs

private lemma norm3_tangent5_eq (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    norm3 (tangent5 a b t) =
      Real.exp (-t) * Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t)) := by
  have hw_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hBpos : 0 < 2 * a ^ 2 + b ^ 2 * Real.exp (2 * t) := by positivity
  rw [norm3, tangent5_norm_sq]
  have hsq : 2 * a ^ 2 * Real.exp (-2 * t) + b ^ 2 =
      (Real.exp (-t) * Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hBpos), exp_neg_sq_eq]
    linear_combination (-b ^ 2) * exp_neg_sq_mul_exp_two t
  rw [hsq]
  exact Real.sqrt_sq (mul_nonneg (le_of_lt hw_pos) (Real.sqrt_nonneg _))

private lemma tangent5_deriv (a b t : ℝ) :
    deriv (fun s : ℝ => curve5 a b s) t = tangent5 a b t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg' (x := t)).exp
  have hx : HasDerivAt (fun s : ℝ => a * Real.exp (-s) * Real.cos s)
      (-(a * Real.exp (-t) * (Real.cos t + Real.sin t))) t := by
    have h := (hexp.const_mul a).mul (Real.hasDerivAt_cos t)
    convert h using 1
    ring
  have hy : HasDerivAt (fun s : ℝ => a * Real.exp (-s) * Real.sin s)
      (a * Real.exp (-t) * (Real.cos t - Real.sin t)) t := by
    have h := (hexp.const_mul a).mul (Real.hasDerivAt_sin t)
    convert h using 1
    ring
  have hz : HasDerivAt (fun s : ℝ => b * s) b t := by
    simpa using (hasDerivAt_id (x := t)).const_mul b
  have hprod := hx.prodMk (hy.prodMk hz)
  have hcurve : HasDerivAt (fun s : ℝ => curve5 a b s)
      (tangent5 a b t) t := by
    simpa only [curve5, tangent5] using hprod
  exact hcurve.deriv

private lemma cross3_tangent5_eq (a b t : ℝ) :
    cross3 (tangent5 a b t) (secondTangent5 a b t) =
      (2 * a * b * Real.exp (-t) * Real.cos t,
        2 * a * b * Real.exp (-t) * Real.sin t,
        2 * a ^ 2 * Real.exp (-t) ^ 2) := by
  have hcs := Real.cos_sq_add_sin_sq t
  apply Prod.ext
  · simp only [cross3, tangent5, secondTangent5]
    ring
  · apply Prod.ext
    · simp only [cross3, tangent5, secondTangent5]
      ring
    · simp only [cross3, tangent5, secondTangent5]
      linear_combination (2 * a ^ 2 * Real.exp (-t) ^ 2) * hcs

private lemma curvature5_eq (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    curvature5 a b t =
      (2 * a * Real.exp t * Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t))) /
        (Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t))) ^ 3 := by
  have hw_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hBpos : 0 < 2 * a ^ 2 + b ^ 2 * Real.exp (2 * t) := by positivity
  have hu_pos : 0 < Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t)) := Real.sqrt_pos.mpr hBpos
  have hv_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t)) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hv_sq : Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t)) ^ 2 =
      a ^ 2 + b ^ 2 * Real.exp (2 * t) := Real.sq_sqrt (by positivity)
  have hcross_sq :
      (cross3 (tangent5 a b t) (secondTangent5 a b t)).1 ^ 2 +
        (cross3 (tangent5 a b t) (secondTangent5 a b t)).2.1 ^ 2 +
        (cross3 (tangent5 a b t) (secondTangent5 a b t)).2.2 ^ 2 =
          (2 * a * Real.exp (-t) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t))) ^ 2 := by
    rw [cross3_tangent5_eq]
    simp only []
    have hcs := Real.cos_sq_add_sin_sq t
    linear_combination
      (4 * a ^ 2 * b ^ 2 * Real.exp (-t) ^ 2) * hcs -
      (4 * a ^ 2 * Real.exp (-t) ^ 4) * hv_sq -
      (4 * a ^ 2 * b ^ 2 * Real.exp (-t) ^ 2) * exp_neg_sq_mul_exp_two t
  have hnorm_cross : norm3 (cross3 (tangent5 a b t) (secondTangent5 a b t)) =
      2 * a * Real.exp (-t) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t)) := by
    rw [norm3, hcross_sq]
    exact Real.sqrt_sq (by positivity)
  rw [curvature5, hnorm_cross, norm3_tangent5_eq a b t ha hb, exp_t_eq_inv]
  have hu_ne : Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t)) ≠ 0 := ne_of_gt hu_pos
  have hv_ne : Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t)) ≠ 0 := ne_of_gt hv_pos
  have hw_ne : Real.exp (-t) ≠ 0 := ne_of_gt hw_pos
  field_simp

public theorem p5_1 : p5_1_stmt := by
  intro a b ha hb t
  refine ⟨tangent5_deriv a b t, ?_, norm3_tangent5_eq a b t ha hb, rfl,
    curvature5_eq a b t ha hb⟩
  rw [norm3, tangent5_norm_sq]

private def Lx5 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def Ly5 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def Lz5 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma Lx5_apply (q : ℝ × ℝ × ℝ) : Lx5 q = q.1 := rfl
private lemma Ly5_apply (q : ℝ × ℝ × ℝ) : Ly5 q = q.2.1 := rfl
private lemma Lz5_apply (q : ℝ × ℝ × ℝ) : Lz5 q = q.2.2 := rfl

private lemma surfF5_hasFDerivAt (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasFDerivAt (surfF5 a b) ((2 / a) • Lx5 + (2 / b) • Ly5 + Lz5) (a, b, 4) := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) Lx5 (a, b, 4) := Lx5.hasFDerivAt
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) Ly5 (a, b, 4) := Ly5.hasFDerivAt
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) Lz5 (a, b, 4) := Lz5.hasFDerivAt
  have hx2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1 ^ 2 / a ^ 2)
      ((2 / a) • Lx5) (a, b, 4) := by
    have h := (hx.pow 2).mul_const ((a ^ 2)⁻¹)
    have hfun : (fun q : ℝ × ℝ × ℝ => q.1 ^ 2 * (a ^ 2)⁻¹) =
        (fun q : ℝ × ℝ × ℝ => q.1 ^ 2 / a ^ 2) := by
      funext q
      ring
    rw [hfun] at h
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro q
    simp [Lx5, ContinuousLinearMap.fst]
    field_simp
  have hy2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 / b ^ 2)
      ((2 / b) • Ly5) (a, b, 4) := by
    have h := (hy.pow 2).mul_const ((b ^ 2)⁻¹)
    have hfun : (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 * (b ^ 2)⁻¹) =
        (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 / b ^ 2) := by
      funext q
      ring
    rw [hfun] at h
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro q
    simp [Ly5]
    field_simp
  have hz0 := hz.sub_const 6
  have hsum := (hz0.add hx2).add hy2
  have hfun : surfF5 a b =
      fun q : ℝ × ℝ × ℝ => q.2.2 - 6 + q.1 ^ 2 / a ^ 2 + q.2.1 ^ 2 / b ^ 2 := rfl
  rw [hfun]
  apply hsum.congr_fderiv
  apply ContinuousLinearMap.ext
  intro q
  simp [Lx5, Ly5, Lz5]
  ring

public theorem p5_2 : p5_2_stmt := by
  intro a b ha hb
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hL := (surfF5_hasFDerivAt a b ha0 hb0).fderiv
  refine ⟨?_, ?_, ?_⟩
  · simp only [surfF5]
    field_simp
    norm_num
  · apply Set.ext
    intro q
    rw [tangentPlane5]
    simp only [Set.mem_ofPred_eq, hL, add_apply, smul_apply, smul_eq_mul,
      Lx5_apply, Ly5_apply, Lz5_apply]
  · apply Set.ext
    intro q
    rw [tangentPlane5]
    simp only [Set.mem_ofPred_eq, hL, add_apply, smul_apply, smul_eq_mul,
      Lx5_apply, Ly5_apply, Lz5_apply]
    constructor
    · intro h
      field_simp at h ⊢
      linarith [h]
    · intro h
      field_simp at h ⊢
      linarith [h]

set_option linter.dupNamespace false in
public theorem p5 : p5_stmt := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma102a.midterm.y2023_spring.p5
