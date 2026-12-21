module

public import awesome_exams.ma127.final.y2020_spring.p12.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p12

open MeasureTheory

public section

private lemma divergence12_eq (p : P3) :
    divergence12 p = 2 * p 0 + 2 * p 1 + 2 * p 2 := by
  unfold divergence12 partialCoord12 vectorField12
  simp [Function.update]

private lemma divergenceIntegrand12_eq (r θ z : ℝ) :
    divergenceIntegrand12 r θ z =
      2 * r ^ 2 * (Real.cos θ + Real.sin θ) + 2 * r * z := by
  unfold divergenceIntegrand12 cylindricalPoint12
  rw [divergence12_eq]
  simp
  ring

private lemma div_innerZ (r θ : ℝ) :
    (∫ z in (0 : ℝ)..1, (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + 2 * r * z)) =
      2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r := by
  let A : ℝ := 2 * r ^ 2 * (Real.cos θ + Real.sin θ)
  have hfun : (fun z : ℝ => 2 * r ^ 2 * (Real.cos θ + Real.sin θ) + 2 * r * z) =
      fun z : ℝ => A + 2 * r * z := by
    funext z
    dsimp only [A]
  rw [hfun]
  have h1 : IntervalIntegrable (fun _ : ℝ => A) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun z : ℝ => 2 * r * z) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  dsimp only [A]
  ring

private lemma div_outerR (θ : ℝ) :
    (∫ r in (0 : ℝ)..2, (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r)) =
      (16 / 3 : ℝ) * (Real.cos θ + Real.sin θ) + 2 := by
  let C : ℝ := 2 * (Real.cos θ + Real.sin θ)
  have hfun : (fun r : ℝ => 2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r) =
      fun r : ℝ => C * r ^ 2 + r := by
    funext r
    dsimp only [C]
    ring
  rw [hfun]
  have h1 : IntervalIntegrable (fun r : ℝ => C * r ^ 2) volume 0 2 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun r : ℝ => r) volume 0 2 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num
  dsimp only [C]
  ring

private lemma div_theta :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((16 / 3 : ℝ) * (Real.cos θ + Real.sin θ) + 2)) = 4 * Real.pi := by
  have h1 : IntervalIntegrable
      (fun θ : ℝ => (16 / 3 : ℝ) * (Real.cos θ + Real.sin θ)) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add h1 h2]
  have hcs : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ + Real.sin θ)) = 0 := by
    have hc : IntervalIntegrable (fun θ : ℝ => Real.cos θ) volume 0 (2 * Real.pi) := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hs : IntervalIntegrable (fun θ : ℝ => Real.sin θ) volume 0 (2 * Real.pi) := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add hc hs, integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  rw [intervalIntegral.integral_const_mul, hcs, intervalIntegral.integral_const]
  simp
  ring

private lemma cos_cos_sin_sin (r θ : ℝ) :
    Real.cos θ * (r * Real.cos θ) + Real.sin θ * (r * Real.sin θ) = r := by
  have h := Real.sin_sq_add_cos_sq θ
  calc
    Real.cos θ * (r * Real.cos θ) + Real.sin θ * (r * Real.sin θ)
        = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r := by
      have h' : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith
      rw [h', mul_one]

private lemma neg_cos_cos_sin_sin (r θ : ℝ) :
    -(r * Real.sin θ * Real.sin θ) - r * Real.cos θ * Real.cos θ = -r := by
  have h := Real.sin_sq_add_cos_sq θ
  calc
    -(r * Real.sin θ * Real.sin θ) - r * Real.cos θ * Real.cos θ
        = -r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = -r := by
      have h' : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := h
      rw [h', mul_one]

private lemma sidePartialFirst (θ z : ℝ) :
    partialFirst12 sideParam12 θ z = ![-2 * Real.sin θ, 2 * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 sideParam12 <;> simp

private lemma sidePartialSecond (θ z : ℝ) :
    partialSecond12 sideParam12 θ z = ![0, 0, 1] := by
  funext i
  fin_cases i <;> unfold partialSecond12 sideParam12 <;> simp

private lemma sideCross (θ z : ℝ) :
    cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z) =
      ![2 * Real.cos θ, 2 * Real.sin θ, 0] := by
  rw [sidePartialFirst θ z, sidePartialSecond θ z]
  simp [cross3]

private lemma topPartialFirst (r θ : ℝ) :
    partialFirst12 topParam12 r θ = ![Real.cos θ, Real.sin θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 topParam12 <;> simp

private lemma topPartialSecond (r θ : ℝ) :
    partialSecond12 topParam12 r θ = ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialSecond12 topParam12 <;> simp

private lemma topCross (r θ : ℝ) :
    cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ) =
      ![0, 0, r] := by
  rw [topPartialFirst r θ, topPartialSecond r θ]
  funext i
  fin_cases i
  · simp [cross3]
  · simp [cross3]
  · simp only [cross3, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, mul_neg,
      sub_neg_eq_add, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact cos_cos_sin_sin r θ

private lemma bottomPartialFirst (θ r : ℝ) :
    partialFirst12 bottomParam12 θ r = ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> unfold partialFirst12 bottomParam12 <;> simp

private lemma bottomPartialSecond (θ r : ℝ) :
    partialSecond12 bottomParam12 θ r = ![Real.cos θ, Real.sin θ, 0] := by
  funext i
  fin_cases i <;> unfold partialSecond12 bottomParam12 <;> simp

private lemma bottomCross (θ r : ℝ) :
    cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r) =
      ![0, 0, -r] := by
  rw [bottomPartialFirst θ r, bottomPartialSecond θ r]
  funext i
  fin_cases i
  · simp [cross3]
  · simp [cross3]
  · simp only [cross3, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val]
    exact neg_cos_cos_sin_sin r θ

private lemma sideIntegrand (θ z : ℝ) :
    dot3 (vectorField12 (sideParam12 θ z))
        (cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z)) =
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3 := by
  rw [sideCross θ z]
  simp [sideParam12, vectorField12, dot3]
  ring

private lemma topIntegrand (r θ : ℝ) :
    dot3 (vectorField12 (topParam12 r θ))
        (cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ)) = r := by
  rw [topCross r θ]
  simp [topParam12, vectorField12, dot3]

private lemma bottomIntegrand (θ r : ℝ) :
    dot3 (vectorField12 (bottomParam12 θ r))
        (cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r)) = 0 := by
  rw [bottomCross θ r]
  simp [bottomParam12, vectorField12, dot3]

private lemma cos3_sin3_integral :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) = 0 := by
  have hc : IntervalIntegrable (fun θ : ℝ => 8 * Real.cos θ ^ 3) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs : IntervalIntegrable (fun θ : ℝ => 8 * Real.sin θ ^ 3) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hcos3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3) = 0 := by
    rw [integral_cos_pow 1]
    simp [Real.sin_two_pi, Real.cos_two_pi, integral_cos]
  have hsin3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3) = 0 := by
    rw [integral_sin_pow 1]
    simp [Real.sin_two_pi, Real.cos_two_pi, integral_sin]
  rw [hcos3, hsin3]
  ring

private lemma sideFlux12_eq : sideFlux12 = 0 := by
  unfold sideFlux12
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        dot3 (vectorField12 (sideParam12 θ z))
          (cross3 (partialFirst12 sideParam12 θ z) (partialSecond12 sideParam12 θ z))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro z _
    exact sideIntegrand θ z
  rw [hstep]
  have hinner : ∀ θ : ℝ, (∫ z in (0 : ℝ)..1,
      (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3)) =
      8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3 := by
    intro θ
    rw [intervalIntegral.integral_const]
    norm_num
  have hstep2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
        (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (8 * Real.cos θ ^ 3 + 8 * Real.sin θ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hstep2, cos3_sin3_integral]

private lemma topFlux12_eq : topFlux12 = 4 * Real.pi := by
  unfold topFlux12
  have hstep : (∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        dot3 (vectorField12 (topParam12 r θ))
          (cross3 (partialFirst12 topParam12 r θ) (partialSecond12 topParam12 r θ))) =
      ∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), r := by
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro θ _
    exact topIntegrand r θ
  rw [hstep]
  have hinner : ∀ r : ℝ, (∫ θ in (0 : ℝ)..(2 * Real.pi), r) = 2 * Real.pi * r := by
    intro r
    rw [intervalIntegral.integral_const]
    simp
  have hstep2 : (∫ r in (0 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi), r) =
      ∫ r in (0 : ℝ)..2, 2 * Real.pi * r := by
    apply intervalIntegral.integral_congr
    intro r _
    exact hinner r
  rw [hstep2]
  rw [show (fun r : ℝ => 2 * Real.pi * r) = fun r : ℝ => (2 * Real.pi) * r from rfl]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

private lemma bottomFlux12_eq : bottomFlux12 = 0 := by
  unfold bottomFlux12
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
        dot3 (vectorField12 (bottomParam12 θ r))
          (cross3 (partialFirst12 bottomParam12 θ r) (partialSecond12 bottomParam12 θ r))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro r _
    exact bottomIntegrand θ r
  rw [hstep]
  simp

theorem p12 : p12_stmt := by
  unfold p12_stmt
  constructor
  · unfold divergenceIntegral12
    have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
          ∫ z in (0 : ℝ)..1, divergenceIntegrand12 r θ z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
          ∫ z in (0 : ℝ)..1,
            (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + 2 * r * z) := by
      apply intervalIntegral.integral_congr
      intro θ _
      apply intervalIntegral.integral_congr
      intro r _
      apply intervalIntegral.integral_congr
      intro z _
      exact divergenceIntegrand12_eq r θ z
    rw [hstep]
    have hstep2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
          ∫ z in (0 : ℝ)..1,
            (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + 2 * r * z)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
          (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r) := by
      apply intervalIntegral.integral_congr
      intro θ _
      apply intervalIntegral.integral_congr
      intro r _
      exact div_innerZ r θ
    rw [hstep2]
    have hstep3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..2,
          (2 * r ^ 2 * (Real.cos θ + Real.sin θ) + r)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((16 / 3 : ℝ) * (Real.cos θ + Real.sin θ) + 2) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact div_outerR θ
    rw [hstep3, div_theta]
  · unfold boundaryFlux12
    rw [sideFlux12_eq, topFlux12_eq, bottomFlux12_eq]
    norm_num

end

end awesome_exams.ma127.final.y2020_spring.p12
