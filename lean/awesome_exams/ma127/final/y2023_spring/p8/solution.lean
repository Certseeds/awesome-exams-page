module

public import awesome_exams.ma127.final.y2023_spring.p8.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p8

open MeasureTheory
open scoped Topology

public section

private lemma p8_Fz_y (p : P3) : partial8 (fun q => vecF8 q 2) 1 p = 0 := by
  unfold partial8
  simp [vecF8]

private lemma p8_Fy_z (p : P3) : partial8 (fun q => vecF8 q 1) 2 p = -p 0 := by
  unfold partial8
  simp [vecF8]

private lemma p8_Fx_z (p : P3) : partial8 (fun q => vecF8 q 0) 2 p = 0 := by
  unfold partial8
  simp [vecF8]

private lemma p8_Fz_x (p : P3) : partial8 (fun q => vecF8 q 2) 0 p = p 2 ^ 2 := by
  unfold partial8
  simp [vecF8]

private lemma p8_Fy_x (p : P3) : partial8 (fun q => vecF8 q 1) 0 p = -p 2 := by
  unfold partial8
  simp [vecF8]

private lemma p8_Fx_y (p : P3) : partial8 (fun q => vecF8 q 0) 1 p = 1 := by
  unfold partial8
  simp [vecF8]

private lemma curlF8_eq (p : P3) :
    curlF8 p = ![p 0, -(p 2) ^ 2, -p 2 - 1] := by
  funext i
  fin_cases i
  · simp [curlF8, p8_Fz_y, p8_Fy_z]
  · simp [curlF8, p8_Fx_z, p8_Fz_x]
  · simp [curlF8, p8_Fy_x, p8_Fx_y]

private lemma tangentR8_eq (r θ : ℝ) :
    tangentR8 r θ = ![Real.cos θ, Real.sin θ / 2, 2 * r] := by
  funext i
  fin_cases i
  · unfold tangentR8 surface8
    simp
  · unfold tangentR8 surface8
    simp
    field_simp
  · unfold tangentR8 surface8
    simp

private lemma tangentTheta8_eq (r θ : ℝ) :
    tangentTheta8 r θ = ![-r * Real.sin θ, r / 2 * Real.cos θ, 0] := by
  funext i
  fin_cases i
  · unfold tangentTheta8 surface8
    simp
  · unfold tangentTheta8 surface8
    simp
  · unfold tangentTheta8 surface8
    simp

private lemma normal8_eq (r θ : ℝ) :
    normal8 r θ = ![-r ^ 2 * Real.cos θ, -2 * r ^ 2 * Real.sin θ, r / 2] := by
  unfold normal8 cross3
  rw [tangentR8_eq, tangentTheta8_eq]
  funext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp
    have htrig := Real.sin_sq_add_cos_sq θ
    linear_combination (r / 2) * htrig

private lemma integrand_eq (r θ : ℝ) :
    dot3 (curlF8 (surface8 r θ)) (normal8 r θ) =
      -(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2 := by
  rw [curlF8_eq, normal8_eq]
  unfold surface8 dot3
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma inner_integral (θ : ℝ) :
    (∫ r in (0 : ℝ)..1,
      (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2)) =
      -Real.cos θ ^ 2 / 4 + (2 / 7) * Real.sin θ - 3 / 8 := by
  let G : ℝ → ℝ := fun r =>
    (-(Real.cos θ ^ 2) / 4 - 1 / 8) * r ^ 4 + (2 * Real.sin θ / 7) * r ^ 7 +
      (-1 / 4) * r ^ 2
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ -
        (r ^ 3 + r) / 2) r := by
    intro r _
    have h4 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * r ^ 3) r := by
      simpa using hasDerivAt_pow 4 r
    have h7 : HasDerivAt (fun r : ℝ => r ^ 7) (7 * r ^ 6) r := by
      simpa using hasDerivAt_pow 7 r
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h := ((h4.const_mul (-(Real.cos θ ^ 2) / 4 - 1 / 8)).add
      (h7.const_mul (2 * Real.sin θ / 7))).add (h2.const_mul (-1 / 4))
    have hfun : (((fun r : ℝ => (-(Real.cos θ ^ 2) / 4 - 1 / 8) * r ^ 4) +
        fun r : ℝ => (2 * Real.sin θ / 7) * r ^ 7) +
        fun r : ℝ => (-1 / 4) * r ^ 2) = G := by
      funext r
      rfl
    rw [hfun] at h
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ =>
      (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2))
      volume 0 1 :=
    (by
      fun_prop : Continuous (fun r : ℝ =>
        (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2))).intervalIntegrable
      0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  simp [G]
  ring

private lemma outer_integral :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (-Real.cos θ ^ 2 / 4 + (2 / 7) * Real.sin θ - 3 / 8)) = -Real.pi := by
  have hfun : (fun θ : ℝ => -Real.cos θ ^ 2 / 4 + (2 / 7) * Real.sin θ - 3 / 8) =
      fun θ : ℝ => ((-1 / 4) * Real.cos θ ^ 2) + ((2 / 7) * Real.sin θ + (-3 / 8)) := by
    funext θ
    ring
  rw [hfun]
  have hc : Continuous (fun θ : ℝ => (-1 / 4) * Real.cos θ ^ 2) := by fun_prop
  have hcs : Continuous (fun θ : ℝ => (2 / 7) * Real.sin θ) := by fun_prop
  have hint1 : IntervalIntegrable (fun θ : ℝ => (-1 / 4) * Real.cos θ ^ 2)
      volume 0 (2 * Real.pi) := hc.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => (2 / 7) * Real.sin θ)
      volume 0 (2 * Real.pi) := hcs.intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun θ : ℝ => (-3 / 8 : ℝ))
      volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable _ _
  have hint23 : IntervalIntegrable (fun θ : ℝ => (2 / 7) * Real.sin θ + (-3 / 8))
      volume 0 (2 * Real.pi) := hint2.add hint3
  rw [intervalIntegral.integral_add hint1 hint23]
  rw [intervalIntegral.integral_add hint2 hint3]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_cos_sq, integral_sin]
  simp only [intervalIntegral.integral_const, smul_eq_mul, Real.cos_zero, Real.sin_zero,
    Real.cos_two_pi, Real.sin_two_pi]
  ring

theorem p8 : p8_stmt := by
  unfold p8_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro r hr θ
    unfold surface8
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    constructor
    · linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq θ
    · nlinarith [hr.1, hr.2]
  · intro r hr θ
    rw [normal8_eq]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith [hr.1]
  · unfold surfaceIntegral8
    have h1 : Set.EqOn
        (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
          dot3 (curlF8 (surface8 r θ)) (normal8 r θ))
        (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
          (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      intro θ _
      apply intervalIntegral.integral_congr
      intro r _
      exact integrand_eq r θ
    rw [intervalIntegral.integral_congr h1]
    have h2 : Set.EqOn
        (fun θ : ℝ => ∫ r in (0 : ℝ)..1,
          (-(r ^ 3) * Real.cos θ ^ 2 + 2 * r ^ 6 * Real.sin θ - (r ^ 3 + r) / 2))
        (fun θ : ℝ => -Real.cos θ ^ 2 / 4 + (2 / 7) * Real.sin θ - 3 / 8)
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      intro θ _
      exact inner_integral θ
    rw [intervalIntegral.integral_congr h2]
    exact outer_integral

end
end awesome_exams.ma127.final.y2023_spring.p8
