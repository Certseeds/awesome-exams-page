module

public import awesome_exams.ma102a.final.y2022_spring.p1.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2022_spring.p1

open Filter MeasureTheory
open scoped Topology Interval

public section

/-! # 第 1 题解答 -/

lemma p1_1_proof : p1_1_stmt := by
  intro f x y hx hf
  have hquot : HasDerivAt (fun t : ℝ => y / t) (-(y / x ^ 2)) x := by
    have h := (hasDerivAt_const x (y : ℝ)).div (hasDerivAt_id x) hx
    have hfun : (fun t : ℝ => y / t) =
        ((fun _ : ℝ => y) : ℝ → ℝ) / ((fun t : ℝ => t) : ℝ → ℝ) := rfl
    rw [hfun]
    refine h.congr_deriv ?_
    simp [id_eq]
    field_simp [hx]
  have hcomp : HasDerivAt (fun t : ℝ => f (y / t))
      (deriv f (y / x) * (-(y / x ^ 2))) x :=
    (hf.hasDerivAt).comp x hquot
  have hprod : HasDerivAt (fun t : ℝ => t * f (y / t))
      (1 * f (y / x) + x * (deriv f (y / x) * (-(y / x ^ 2)))) x :=
    (hasDerivAt_id x).mul hcomp
  have hlin : HasDerivAt (fun t : ℝ => t * y) (1 * y) x :=
    (hasDerivAt_id x).mul_const y
  have hsum := hlin.add hprod
  have hz : HasDerivAt (fun t : ℝ => z1 f t y)
      ((1 * y) + (1 * f (y / x) + x * (deriv f (y / x) * (-(y / x ^ 2))))) x := by
    have hfun : (fun t : ℝ => z1 f t y) =
        (fun t => t * y) + (fun t => t * f (y / t)) := by
      ext t; simp [z1]
    rw [hfun]
    exact hsum
  have hzderiv : HasDerivAt (fun t : ℝ => z1 f t y)
      (y + f (y / x) - y / x * deriv f (y / x)) x := by
    refine hz.congr_deriv ?_
    field_simp [hx]
    ring
  -- y partial
  have hquot2 : HasDerivAt (fun s : ℝ => s / x) (1 / x) y := by
    have h := (hasDerivAt_id y).div (hasDerivAt_const y x) hx
    have hfun : (fun s : ℝ => s / x) =
        ((fun s : ℝ => s) : ℝ → ℝ) / ((fun _ : ℝ => x) : ℝ → ℝ) := rfl
    rw [hfun]
    refine h.congr_deriv ?_
    simp [id_eq]
    field_simp [hx]
  have hcomp2 : HasDerivAt (fun s : ℝ => f (s / x))
      (deriv f (y / x) * (1 / x)) y :=
    (hf.hasDerivAt).comp y hquot2
  have hprod2 : HasDerivAt (fun s : ℝ => x * f (s / x))
      (x * (deriv f (y / x) * (1 / x))) y :=
    hcomp2.const_mul x
  have hlin2 : HasDerivAt (fun s : ℝ => x * s) (x * 1) y :=
    (hasDerivAt_id y).const_mul x
  have hsum2 := hlin2.add hprod2
  have hz2 : HasDerivAt (fun s : ℝ => z1 f x s)
      ((x * 1) + x * (deriv f (y / x) * (1 / x))) y := by
    have hfun : (fun s : ℝ => z1 f x s) =
        (fun s => x * s) + (fun s => x * f (s / x)) := by
      ext s; simp [z1]
    rw [hfun]
    exact hsum2
  have hz2deriv : HasDerivAt (fun s : ℝ => z1 f x s)
      (x + deriv f (y / x)) y := by
    refine hz2.congr_deriv ?_
    field_simp [hx]
  exact ⟨hzderiv, hz2deriv⟩

lemma p1_2_proof : p1_2_stmt := by
  change HasDerivAt (fun t : ℝ => u12 (1 + t / Real.sqrt 2) (1 + t / Real.sqrt 2))
    ((5 / 2 : ℝ) * Real.sqrt 2 * Real.exp 1) 0
  let s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := by
    dsimp [s]
    rw [Real.sq_sqrt]
    norm_num
  have hspos : 0 < s := by
    dsimp [s]
    positivity
  have hsne : s ≠ 0 := ne_of_gt hspos
  have h1 : HasDerivAt (fun t : ℝ => 1 + t / s) (1 / s) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t / s) (1 / s) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const s
    exact hlin.const_add 1
  have hsq : HasDerivAt (fun t : ℝ => (1 + t / s) ^ 2) (2 * (1 / s)) 0 := by
    have h := h1.pow 2
    refine h.congr_deriv ?_
    simp
  have hcube : HasDerivAt (fun t : ℝ => (1 + t / s) ^ 3) (3 * (1 / s)) 0 := by
    have h := h1.pow 3
    refine h.congr_deriv ?_
    simp
  have hxy : HasDerivAt (fun t : ℝ => (1 + t / s) * (1 + t / s)) (2 * (1 / s)) 0 := by
    have h := h1.mul h1
    refine h.congr_deriv ?_
    simp
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp ((1 + t / s) * (1 + t / s)))
      (Real.exp 1 * (2 * (1 / s))) 0 := by
    have h := hxy.exp
    refine h.congr_deriv ?_
    simp
  have hfull : HasDerivAt (fun t : ℝ => (1 + t / s) ^ 3 * Real.exp ((1 + t / s) * (1 + t / s)))
      ((3 * (1 / s)) * Real.exp 1 + 1 * (Real.exp 1 * (2 * (1 / s)))) 0 := by
    have h := hcube.mul hexp
    refine h.congr_deriv ?_
    simp
  have hfinalval : (3 * (1 / s)) * Real.exp 1 + 1 * (Real.exp 1 * (2 * (1 / s)))
      = (5 / 2 : ℝ) * Real.sqrt 2 * Real.exp 1 := by
    dsimp [s]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
    field_simp [ne_of_gt hpos]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hfun : (fun t : ℝ => u12 (1 + t / Real.sqrt 2) (1 + t / Real.sqrt 2)) =
      fun t : ℝ => (1 + t / s) ^ 3 * Real.exp ((1 + t / s) * (1 + t / s)) := by
    ext t
    simp [u12, s]
    ring
  rw [hfun]
  exact hfull.congr_deriv hfinalval

lemma p1_3_proof : p1_3_stmt := by
  intro u v x y hxy h1x h2x hdux hdvx h1y h2y hduy hdvy
  -- x-direction
  let dux : ℝ := deriv (fun t : ℝ => u t y) x
  let dvx : ℝ := deriv (fun t : ℝ => v t y) x
  have hux : HasDerivAt (fun t : ℝ => u t y) dux x := hdux.hasDerivAt
  have hvx : HasDerivAt (fun t : ℝ => v t y) dvx x := hdvx.hasDerivAt
  have hA1 : HasDerivAt (fun t : ℝ => t * u t y) (u x y + x * dux) x := by
    have h := (hasDerivAt_id x).mul hux
    have hval : 1 * u x y + x * dux = u x y + x * dux := by ring
    exact h.congr_deriv hval
  have hB1 : HasDerivAt (fun t : ℝ => y * v t y) (y * dvx) x := hvx.const_mul y
  have hlin1 : HasDerivAt (fun t : ℝ => t * u t y - y * v t y)
      (u x y + x * dux - y * dvx) x := by
    have h := hA1.sub hB1
    exact h
  have hconst1 : HasDerivAt (fun t : ℝ => t * u t y - y * v t y) 0 x := by
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [h1x] with t ht
    dsimp [implEq1] at ht
    exact ht
  have heq1 : u x y + x * dux - y * dvx = 0 := by
    have h1u := hlin1.deriv
    have h2u := hconst1.deriv
    rw [h1u] at h2u
    exact h2u
  -- second equation for x-direction
  have hA2 : HasDerivAt (fun t : ℝ => y * u t y) (y * dux) x := hux.const_mul y
  have hB2 : HasDerivAt (fun t : ℝ => t * v t y) (v x y + x * dvx) x := by
    have h := (hasDerivAt_id x).mul hvx
    have hval : 1 * v x y + x * dvx = v x y + x * dvx := by ring
    exact h.congr_deriv hval
  have hlin2 : HasDerivAt (fun t : ℝ => y * u t y + t * v t y)
      (y * dux + (v x y + x * dvx)) x := hA2.add hB2
  have hconst2 : HasDerivAt (fun t : ℝ => y * u t y + t * v t y) 0 x := by
    have hc : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [h2x] with t ht
    dsimp [implEq2] at ht
    exact ht
  have heq2 : y * dux + (v x y + x * dvx) = 0 := by
    have h1u := hlin2.deriv
    have h2u := hconst2.deriv
    rw [h1u] at h2u
    exact h2u
  have hxy1 : x * u x y - y * v x y = 1 := h1x.self_of_nhds
  have hxy2 : y * u x y + x * v x y = 0 := h2x.self_of_nhds
  have hux_sol : u x y = x / (x ^ 2 + y ^ 2) := by
    rw [eq_div_iff hxy]
    calc
      u x y * (x ^ 2 + y ^ 2) =
        x * (x * u x y - y * v x y) + y * (y * u x y + x * v x y) := by ring
      _ = x * 1 + y * 0 := by rw [hxy1, hxy2]
      _ = x := by ring
  have hvx_sol : v x y = -y / (x ^ 2 + y ^ 2) := by
    rw [eq_div_iff hxy]
    calc
      v x y * (x ^ 2 + y ^ 2) =
        (-y) * (x * u x y - y * v x y) + x * (y * u x y + x * v x y) := by ring
      _ = (-y) * 1 + x * 0 := by rw [hxy1, hxy2]
      _ = -y := by ring
  have hdux_val : dux = (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hraw : dux = -(x * u x y + y * v x y) / (x ^ 2 + y ^ 2) := by
      rw [eq_div_iff hxy]
      have hmul1 : x * (u x y + x * dux - y * dvx) = 0 := by rw [heq1]; ring
      have hmul2 : y * (y * dux + (v x y + x * dvx)) = 0 := by rw [heq2]; ring
      nlinarith
    rw [hraw, hux_sol, hvx_sol]
    field_simp [hxy]
    ring
  have hdvx_val : dvx = (2 * x * y) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hraw : dvx = (-x * v x y + y * u x y) / (x ^ 2 + y ^ 2) := by
      rw [eq_div_iff hxy]
      have hmul1 : (-y) * (u x y + x * dux - y * dvx) = 0 := by rw [heq1]; ring
      have hmul2 : x * (y * dux + (v x y + x * dvx)) = 0 := by rw [heq2]; ring
      nlinarith
    rw [hraw, hux_sol, hvx_sol]
    field_simp [hxy]
    ring
  have hres_xu : HasDerivAt (fun t : ℝ => u t y)
      ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x :=
    hux.congr_deriv hdux_val
  have hres_xv : HasDerivAt (fun t : ℝ => v t y)
      ((2 * x * y) / (x ^ 2 + y ^ 2) ^ 2) x :=
    hvx.congr_deriv hdvx_val
  -- y-direction
  let duy' : ℝ := deriv (fun s : ℝ => u x s) y
  let dvy' : ℝ := deriv (fun s : ℝ => v x s) y
  have huy' : HasDerivAt (fun s : ℝ => u x s) duy' y := hduy.hasDerivAt
  have hvy' : HasDerivAt (fun s : ℝ => v x s) dvy' y := hdvy.hasDerivAt
  have hC1 : HasDerivAt (fun s : ℝ => x * u x s) (x * duy') y := huy'.const_mul x
  have hD1 : HasDerivAt (fun s : ℝ => s * v x s) (v x y + y * dvy') y := by
    have h := (hasDerivAt_id y).mul hvy'
    have hval : 1 * v x y + y * dvy' = v x y + y * dvy' := by ring
    exact h.congr_deriv hval
  have hlin3 : HasDerivAt (fun s : ℝ => x * u x s - s * v x s)
      (x * duy' - (v x y + y * dvy')) y := hC1.sub hD1
  have hconst3 : HasDerivAt (fun s : ℝ => x * u x s - s * v x s) 0 y := by
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := hasDerivAt_const y 1
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [h1y] with s hs
    dsimp [implEq1] at hs
    exact hs
  have heq3 : x * duy' - (v x y + y * dvy') = 0 := by
    have h1u := hlin3.deriv
    have h2u := hconst3.deriv
    rw [h1u] at h2u
    exact h2u
  have hC2 : HasDerivAt (fun s : ℝ => s * u x s) (u x y + y * duy') y := by
    have h := (hasDerivAt_id y).mul huy'
    have hval : 1 * u x y + y * duy' = u x y + y * duy' := by ring
    exact h.congr_deriv hval
  have hD2 : HasDerivAt (fun s : ℝ => x * v x s) (x * dvy') y := hvy'.const_mul x
  have hlin4 : HasDerivAt (fun s : ℝ => s * u x s + x * v x s)
      ((u x y + y * duy') + x * dvy') y := hC2.add hD2
  have hconst4 : HasDerivAt (fun s : ℝ => s * u x s + x * v x s) 0 y := by
    have hc : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := hasDerivAt_const y 0
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [h2y] with s hs
    dsimp [implEq2] at hs
    exact hs
  have heq4 : (u x y + y * duy') + x * dvy' = 0 := by
    have h1u := hlin4.deriv
    have h2u := hconst4.deriv
    rw [h1u] at h2u
    exact h2u
  have hduy_val : duy' = -(2 * x * y) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hraw : duy' = (x * v x y - y * u x y) / (x ^ 2 + y ^ 2) := by
      rw [eq_div_iff hxy]
      have hmul1 : x * (x * duy' - (v x y + y * dvy')) = 0 := by rw [heq3]; ring
      have hmul2 : y * ((u x y + y * duy') + x * dvy') = 0 := by rw [heq4]; ring
      nlinarith
    rw [hraw, hux_sol, hvx_sol]
    field_simp [hxy]
    ring
  have hdvy_val : dvy' = (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    have hraw : dvy' = -(x * u x y + y * v x y) / (x ^ 2 + y ^ 2) := by
      rw [eq_div_iff hxy]
      have hmul1 : y * (x * duy' - (v x y + y * dvy')) = 0 := by rw [heq3]; ring
      have hmul2 : x * ((u x y + y * duy') + x * dvy') = 0 := by rw [heq4]; ring
      nlinarith
    rw [hraw, hux_sol, hvx_sol]
    field_simp [hxy]
    ring
  have hres_yu : HasDerivAt (fun s : ℝ => u x s)
      (-(2 * x * y) / (x ^ 2 + y ^ 2) ^ 2) y :=
    huy'.congr_deriv hduy_val
  have hres_yv : HasDerivAt (fun s : ℝ => v x s)
      ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y :=
    hvy'.congr_deriv hdvy_val
  exact ⟨hres_xu, hres_yu, hres_xv, hres_yv⟩

lemma p1_4_proof : p1_4_stmt := by
  intro a ha
  change lineIntegral14 a = Real.pi / 2 * a * Real.exp a
  have hre : ∀ t : ℝ, deriv (fun s : ℝ => (circleArc a s).1) t = -a * Real.sin t := by
    intro t
    have h := (Real.hasDerivAt_cos t).const_mul a
    have hfun : (fun s : ℝ => (circleArc a s).1) = fun s : ℝ => a * Real.cos s := by
      ext s; rfl
    rw [hfun]
    have hd := h.deriv
    rw [hd]
    ring
  have him : ∀ t : ℝ, deriv (fun s : ℝ => (circleArc a s).2) t = a * Real.cos t := by
    intro t
    have h := (Real.hasDerivAt_sin t).const_mul a
    have hfun : (fun s : ℝ => (circleArc a s).2) = fun s : ℝ => a * Real.sin s := by
      ext s; rfl
    rw [hfun]
    have hd := h.deriv
    rw [hd]
  have hconst : ∀ t : ℝ,
      Real.exp (Real.sqrt ((circleArc a t).1 ^ 2 + (circleArc a t).2 ^ 2)) *
        Real.sqrt ((deriv (fun s : ℝ => (circleArc a s).1) t) ^ 2 +
          (deriv (fun s : ℝ => (circleArc a s).2) t) ^ 2) =
      a * Real.exp a := by
    intro t
    rw [hre t, him t]
    have hsq : (circleArc a t).1 ^ 2 + (circleArc a t).2 ^ 2 = a ^ 2 := by
      dsimp [circleArc]
      have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      nlinarith
    have hsq2 : (-a * Real.sin t) ^ 2 + (a * Real.cos t) ^ 2 = a ^ 2 := by
      have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [hsq, hsq2]
    have habs : Real.sqrt (a ^ 2) = a := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ha]
    rw [habs]
    ring
  rw [lineIntegral14]
  have hcongr : (∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.exp (Real.sqrt ((circleArc a t).1 ^ 2 + (circleArc a t).2 ^ 2)) *
        Real.sqrt ((deriv (fun s : ℝ => (circleArc a s).1) t) ^ 2 +
          (deriv (fun s : ℝ => (circleArc a s).2) t) ^ 2)) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), a * Real.exp a := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hconst t
  rw [hcongr]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem p1_1 : p1_1_stmt := p1_1_proof

theorem p1_2 : p1_2_stmt := p1_2_proof

theorem p1_3 : p1_3_stmt := p1_3_proof

theorem p1_4 : p1_4_stmt := p1_4_proof

theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4⟩

end

end awesome_exams.ma102a.final.y2022_spring.p1
