module

public import awesome_exams.ma127.final.y2020_spring.p11.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p11

open MeasureTheory

public section

private lemma curl11_eq (p : P3) : curl11 p = ![-p 0, -2 * p 0, p 2 - 1] := by
  funext i
  fin_cases i
  · unfold curl11 partialCoordVec11 vectorField11
    simp [Function.update]
  · unfold curl11 partialCoordVec11 vectorField11
    simp [Function.update]
  · unfold curl11 partialCoordVec11 vectorField11
    simp [Function.update]

private lemma planeDx11_eq (x y : ℝ) : planeDx11 x y = ![1, 0, -1] := by
  funext i
  fin_cases i <;> unfold planeDx11 planeParam11 <;> simp

private lemma planeDy11_eq (x y : ℝ) : planeDy11 x y = ![0, 1, -1] := by
  funext i
  fin_cases i <;> unfold planeDy11 planeParam11 <;> simp

private lemma orientedArea11_eq (x y : ℝ) : orientedArea11 x y = ![1, 1, 1] := by
  unfold orientedArea11
  rw [planeDx11_eq x y, planeDy11_eq x y]
  simp [cross3]

private lemma curveVel11_segAB (t : ℝ) : curveVel11 segAB11 t = ![-1, 1, 0] := by
  funext i
  fin_cases i <;> unfold curveVel11 segAB11 <;> simp

private lemma curveVel11_segBC (t : ℝ) : curveVel11 segBC11 t = ![0, -1, 1] := by
  funext i
  fin_cases i <;> unfold curveVel11 segBC11 <;> simp

private lemma curveVel11_segCA (t : ℝ) : curveVel11 segCA11 t = ![1, 0, -1] := by
  funext i
  fin_cases i <;> unfold curveVel11 segCA11 <;> simp

private lemma integrandAB (t : ℝ) :
    dot3 (vectorField11 (segAB11 t)) (curveVel11 segAB11 t) = -t := by
  rw [curveVel11_segAB t]
  simp [segAB11, vectorField11, dot3]

private lemma integrandBC (t : ℝ) :
    dot3 (vectorField11 (segBC11 t)) (curveVel11 segBC11 t) = 0 := by
  rw [curveVel11_segBC t]
  simp [segBC11, vectorField11, dot3]

private lemma integrandCA (t : ℝ) :
    dot3 (vectorField11 (segCA11 t)) (curveVel11 segCA11 t) = -t ^ 2 := by
  rw [curveVel11_segCA t]
  simp [segCA11, vectorField11, dot3]

private lemma lineIntegral11_segAB : lineIntegral11 segAB11 = -(1 / 2 : ℝ) := by
  unfold lineIntegral11
  have hcongr : (fun t : ℝ => dot3 (vectorField11 (segAB11 t)) (curveVel11 segAB11 t)) =
      fun t : ℝ => -t := by
    funext t
    exact integrandAB t
  rw [hcongr, intervalIntegral.integral_neg, integral_id]
  norm_num

private lemma lineIntegral11_segBC : lineIntegral11 segBC11 = 0 := by
  unfold lineIntegral11
  have hcongr : (fun t : ℝ => dot3 (vectorField11 (segBC11 t)) (curveVel11 segBC11 t)) =
      fun _ : ℝ => (0 : ℝ) := by
    funext t
    exact integrandBC t
  rw [hcongr]
  simp

private lemma lineIntegral11_segCA : lineIntegral11 segCA11 = -(1 / 3 : ℝ) := by
  unfold lineIntegral11
  have hcongr : (fun t : ℝ => dot3 (vectorField11 (segCA11 t)) (curveVel11 segCA11 t)) =
      fun t : ℝ => -t ^ 2 := by
    funext t
    exact integrandCA t
  rw [hcongr, intervalIntegral.integral_neg, integral_pow]
  norm_num

private lemma planeDot11 (x y : ℝ) :
    dot3 (curl11 (planeParam11 x y)) (orientedArea11 x y) = -4 * x - y := by
  have hcurl : curl11 (planeParam11 x y) = ![-x, -2 * x, -x - y] := by
    rw [curl11_eq (planeParam11 x y)]
    funext i
    fin_cases i
    · simp [planeParam11]
    · simp [planeParam11]
    · simp [planeParam11]
      ring
  rw [hcurl, orientedArea11_eq x y]
  simp [dot3]
  ring

private lemma innerSurface11 (x : ℝ) (hx : x ≤ 1) :
    (∫ y in (0 : ℝ)..(1 - x), (-4 * x - y)) = -4 * x * (1 - x) - (1 - x) ^ 2 / 2 := by
  have h01 : (0 : ℝ) ≤ 1 - x := by linarith
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) (1 - x),
      HasDerivAt (fun y : ℝ => -4 * x * y - y ^ 2 / 2) (-4 * x - y) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -4 * x * y) (-4 * x) y := by
      have h := (hasDerivAt_id y).const_mul (-4 * x)
      simpa [id] using h
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
      have h := (hasDerivAt_pow 2 y).div_const 2
      convert h using 1
      ring_nf
    convert h1.sub h2 using 1
  have hcont : ContinuousOn (fun y : ℝ => -4 * x * y - y ^ 2 / 2)
      (Set.Icc 0 (1 - x)) := by fun_prop
  have hint : IntervalIntegrable (fun y : ℝ => -4 * x - y) volume 0 (1 - x) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hcont hderiv hint]
  ring

private lemma outerSurface11 :
    (∫ x in (0 : ℝ)..1, (-4 * x * (1 - x) - (1 - x) ^ 2 / 2)) = -(5 / 6 : ℝ) := by
  have hcongr : (fun x : ℝ => -4 * x * (1 - x) - (1 - x) ^ 2 / 2) =
      fun x : ℝ => -(1 / 2 : ℝ) - 3 * x + (7 / 2 : ℝ) * x ^ 2 := by
    funext x
    ring
  rw [hcongr]
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ => -(1 / 2 : ℝ) * x - (3 / 2 : ℝ) * x ^ 2 +
      (7 / 6 : ℝ) * x ^ 3) (Set.Icc 0 1) := by fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x - (3 / 2 : ℝ) * x ^ 2 +
        (7 / 6 : ℝ) * x ^ 3)
        (-(1 / 2 : ℝ) - 3 * x + (7 / 2 : ℝ) * x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) x := by
      have h := (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
      simpa [id] using h
    have h2 : HasDerivAt (fun x : ℝ => -(3 / 2 : ℝ) * x ^ 2) (-3 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (-(3 / 2 : ℝ))
      convert h using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => (7 / 6 : ℝ) * x ^ 3)
        ((7 / 2 : ℝ) * x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).const_mul (7 / 6 : ℝ)
      convert h using 1
      ring
    convert (h1.add h2).add h3 using 1
    · funext x
      simp only [Pi.add_apply]
      ring
    · ring
  have hint : IntervalIntegrable
      (fun x : ℝ => -(1 / 2 : ℝ) - 3 * x + (7 / 2 : ℝ) * x ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint]
  norm_num

theorem p11 : p11_stmt := by
  unfold p11_stmt
  constructor
  · unfold circulation11
    rw [lineIntegral11_segAB, lineIntegral11_segBC, lineIntegral11_segCA]
    norm_num
  · unfold surfaceFlux11
    have hstep : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
        dot3 (curl11 (planeParam11 x y)) (orientedArea11 x y)) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (-4 * x - y) := by
      apply intervalIntegral.integral_congr
      intro x _
      apply intervalIntegral.integral_congr
      intro y _
      exact planeDot11 x y
    rw [hstep]
    have hinner : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (-4 * x - y)) =
        ∫ x in (0 : ℝ)..1, (-4 * x * (1 - x) - (1 - x) ^ 2 / 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
      exact innerSurface11 x hx'.2
    rw [hinner, outerSurface11]

end

end awesome_exams.ma127.final.y2020_spring.p11
