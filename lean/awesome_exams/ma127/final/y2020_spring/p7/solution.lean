module

public import awesome_exams.ma127.final.y2020_spring.p7.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p7

open Filter
open scoped Topology

public section

private noncomputable def g4 (u : ℝ) : ℝ := 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
private noncomputable def g4p (u : ℝ) : ℝ := -u + u ^ 3 / 6 + Real.sin u
private noncomputable def h6 (u : ℝ) : ℝ := u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u
private noncomputable def g6 (u : ℝ) : ℝ :=
  Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)

private lemma g4_deriv (u : ℝ) : deriv g4 u = g4p u := by
  unfold g4 g4p
  simp (disch := fun_prop)
  ring

private lemma g4p_deriv (u : ℝ) : deriv g4p u = -1 + u ^ 2 / 2 + Real.cos u := by
  unfold g4p
  simp (disch := fun_prop)
  ring

private lemma h6_deriv (u : ℝ) : deriv h6 u = g4 u := by
  unfold h6 g4
  simp (disch := fun_prop)
  ring

private lemma g6_deriv (u : ℝ) : deriv g6 u = h6 u := by
  unfold g6 h6
  simp (disch := fun_prop)
  ring

private lemma monotone_of_deriv_nonneg' {f f' : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (hderiv : ∀ u, deriv f u = f' u)
    (hf' : ∀ u, 0 ≤ f' u) : Monotone f := by
  apply monotone_of_deriv_nonneg hdiff
  intro u
  rw [hderiv u]
  exact hf' u

private lemma g4p_mono : Monotone g4p := by
  apply monotone_of_deriv_nonneg' (f' := fun u => -1 + u ^ 2 / 2 + Real.cos u)
  · unfold g4p
    fun_prop
  · intro u
    exact g4p_deriv u
  · intro u
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

private lemma nonneg_of_even_deriv_nonneg {f f' : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (heven : ∀ u, f (-u) = f u) (hf0 : f 0 = 0)
    (hderiv : ∀ u, deriv f u = f' u)
    (hf' : ∀ u, 0 ≤ u → 0 ≤ f' u) : ∀ u, 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn
      (hdiff.differentiableOn.mono (Set.subset_univ _))
    intro u hu
    rw [interior_Ici] at hu
    rw [hderiv u]
    exact hf' u (le_of_lt hu)
  intro u
  by_cases hu : 0 ≤ u
  · have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
      (show u ∈ Set.Ici (0 : ℝ) from hu) hu
    rwa [hf0] at h
  · have hu' : (0 : ℝ) ≤ -u := by linarith
    have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
      (show -u ∈ Set.Ici (0 : ℝ) from hu') hu'
    rw [hf0] at h
    rwa [heven u] at h

private lemma g4_nonneg (u : ℝ) : 0 ≤ g4 u := by
  apply nonneg_of_even_deriv_nonneg (f' := g4p)
  · unfold g4
    fun_prop
  · intro v
    unfold g4
    rw [Real.cos_neg]
    ring
  · unfold g4
    norm_num
  · exact g4_deriv
  · intro v hv
    have h := g4p_mono hv
    have h0 : g4p 0 = 0 := by unfold g4p; simp
    rwa [h0] at h

private lemma h6_mono : Monotone h6 := by
  apply monotone_of_deriv_nonneg' (f' := g4)
  · unfold h6
    fun_prop
  · exact h6_deriv
  · exact g4_nonneg

private lemma h6_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ h6 u := by
  have h := h6_mono hu
  have h0 : h6 0 = 0 := by unfold h6; simp
  rwa [h0] at h

private lemma g6_nonneg (u : ℝ) : 0 ≤ g6 u := by
  apply nonneg_of_even_deriv_nonneg (f' := h6)
  · unfold g6
    fun_prop
  · intro v
    unfold g6
    rw [Real.cos_neg]
    ring
  · unfold g6
    norm_num
  · exact g6_deriv
  · intro v hv
    exact h6_nonneg hv

private lemma sq_bound_half {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  norm_num at h
  exact h

private lemma sqrt_upper {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.sqrt (1 - x ^ 2) ≤ 1 - x ^ 2 / 2 - x ^ 4 / 8 := by
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2le : x ^ 2 ≤ 1 / 4 := sq_bound_half hx
  have hx4le : x ^ 4 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hx2 hx2le 2
    rwa [show (x ^ 2) ^ 2 = x ^ 4 by ring, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
  have h1x2 : 0 ≤ 1 - x ^ 2 := by linarith
  have hA_nonneg : 0 ≤ 1 - x ^ 2 / 2 - x ^ 4 / 8 := by nlinarith
  have hdiff : (1 - x ^ 2 / 2 - x ^ 4 / 8) ^ 2 - (1 - x ^ 2) = x ^ 6 / 8 + x ^ 8 / 64 := by
    ring
  have hnn : 0 ≤ x ^ 6 / 8 + x ^ 8 / 64 := by positivity
  have hA2 : 1 - x ^ 2 ≤ (1 - x ^ 2 / 2 - x ^ 4 / 8) ^ 2 := by linarith
  have hsqrt_sq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2
  have hle_sq : (Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (1 - x ^ 2 / 2 - x ^ 4 / 8) ^ 2 := by
    rw [hsqrt_sq]; exact hA2
  have h := sq_le_sq.mp hle_sq
  rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hA_nonneg] at h

private lemma sqrt_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6 ≤ Real.sqrt (1 - x ^ 2) := by
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2le : x ^ 2 ≤ 1 / 4 := sq_bound_half hx
  have hx4le : x ^ 4 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hx2 hx2le 2
    rwa [show (x ^ 2) ^ 2 = x ^ 4 by ring, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
  have hx6le : x ^ 6 ≤ 1 / 64 := by
    have h := pow_le_pow_left₀ hx2 hx2le 3
    rwa [show (x ^ 2) ^ 3 = x ^ 6 by ring, show (1 / 4 : ℝ) ^ 3 = 1 / 64 by norm_num] at h
  have h1x2 : 0 ≤ 1 - x ^ 2 := by linarith
  have hB_nonneg : 0 ≤ 1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6 := by nlinarith
  have hdiff : (1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6) ^ 2 - (1 - x ^ 2) =
      x ^ 6 * (-(15 / 8 : ℝ) + (65 / 64 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 + x ^ 6) := by
    ring
  have hbr : -(15 / 8 : ℝ) + (65 / 64 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 + x ^ 6 ≤ 0 := by
    nlinarith [hx2, hx2le, hx4le, hx6le]
  have hB2 : (1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6) ^ 2 ≤ 1 - x ^ 2 := by
    have hx6nn : 0 ≤ x ^ 6 := by positivity
    have : x ^ 6 * (-(15 / 8 : ℝ) + (65 / 64 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 + x ^ 6) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx6nn hbr
    linarith [hdiff, this]
  have hsqrt_sq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2
  have hle_sq : (1 - x ^ 2 / 2 - x ^ 4 / 8 - x ^ 6) ^ 2 ≤ (Real.sqrt (1 - x ^ 2)) ^ 2 := by
    rw [hsqrt_sq]; exact hB2
  have h := sq_le_sq.mp hle_sq
  rwa [abs_of_nonneg hB_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)] at h

private lemma abs_sin_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x| - |x| ^ 3 / 6 ≤ |Real.sin x| ∧
      |Real.sin x| ≤ |x| - |x| ^ 3 / 6 + |x| ^ 5 / 120 := by
  have hpi : |x| ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsin_abs : |Real.sin x| = Real.sin |x| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi
  rw [hsin_abs]
  constructor
  · exact Real.sin_ge_sub_cube (abs_nonneg x)
  · have h := h6_nonneg (abs_nonneg x)
    unfold h6 at h
    linarith

private lemma sin_sq_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x| ^ 2 - |x| ^ 4 / 3 ≤ Real.sin x ^ 2 ∧
      Real.sin x ^ 2 ≤ |x| ^ 2 - |x| ^ 4 / 3 + |x| ^ 6 := by
  let t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have ht2le : t ^ 2 ≤ 1 / 4 := sq_bound_half (x := t) (by simpa [t] using hx)
  have hbound := abs_sin_bounds hx
  have hl_nonneg : 0 ≤ t - t ^ 3 / 6 := by
    have hfac : t - t ^ 3 / 6 = t * (1 - t ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_nonneg ht0 (by linarith [ht2le])
  have hL : t - t ^ 3 / 6 ≤ |Real.sin x| := hbound.1
  have hU : |Real.sin x| ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := hbound.2
  have hs2_eq : |Real.sin x| ^ 2 = Real.sin x ^ 2 := sq_abs _
  constructor
  · have h1 : (t - t ^ 3 / 6) ^ 2 ≤ |Real.sin x| ^ 2 :=
      pow_le_pow_left₀ hl_nonneg hL 2
    rw [hs2_eq] at h1
    have h2 : t ^ 2 - t ^ 4 / 3 ≤ (t - t ^ 3 / 6) ^ 2 := by
      have hE : (t - t ^ 3 / 6) ^ 2 = t ^ 2 - t ^ 4 / 3 + t ^ 6 / 36 := by ring
      linarith [hE, pow_nonneg ht0 6]
    linarith
  · have hU_nonneg : 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by linarith [hU, abs_nonneg (Real.sin x)]
    have h1 : |Real.sin x| ^ 2 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg (Real.sin x)) hU 2
    rw [hs2_eq] at h1
    have hpoly : (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 ≤ t ^ 2 - t ^ 4 / 3 + t ^ 6 := by
      have hE : (t - t ^ 3 / 6 + t ^ 5 / 120) ^ 2 =
          t ^ 2 - t ^ 4 / 3 + (2 / 45) * t ^ 6 - t ^ 8 / 360 + t ^ 10 / 14400 := by ring
      have hbr : (2 / 45 : ℝ) * t ^ 6 - t ^ 8 / 360 + t ^ 10 / 14400 ≤ t ^ 6 := by
        have ht6nn : 0 ≤ t ^ 6 := pow_nonneg ht0 6
        have ht4le : t ^ 4 ≤ 1 / 16 := by
          have h := pow_le_pow_left₀ (sq_nonneg t) ht2le 2
          rwa [show (t ^ 2) ^ 2 = t ^ 4 by ring,
            show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
        have hstep1 : (2 / 45 : ℝ) * t ^ 6 - t ^ 8 / 360 + t ^ 10 / 14400 ≤
            (2 / 45 : ℝ) * t ^ 6 + t ^ 10 / 14400 := by
          have h8 : 0 ≤ t ^ 8 / 360 := by positivity
          linarith
        have h10 : t ^ 10 ≤ t ^ 6 / 16 := by
          have hEq : t ^ 10 = t ^ 6 * t ^ 4 := by ring
          rw [hEq]
          have hmul := mul_le_mul_of_nonneg_left ht4le ht6nn
          linarith
        have hstep2 : (2 / 45 : ℝ) * t ^ 6 + t ^ 10 / 14400 ≤ t ^ 6 := by
          have hdiv : t ^ 10 / 14400 ≤ (t ^ 6 / 16) / 14400 :=
            div_le_div_of_nonneg_right h10 (by norm_num)
          have hle : (t ^ 6 / 16) / 14400 ≤ t ^ 6 := by
            have hcoef : (1 / 16 : ℝ) / 14400 ≤ 43 / 45 := by norm_num
            calc
              (t ^ 6 / 16) / 14400 = t ^ 6 * ((1 / 16) / 14400) := by ring
              _ ≤ t ^ 6 * (43 / 45) := mul_le_mul_of_nonneg_left hcoef ht6nn
              _ ≤ t ^ 6 := by nlinarith [ht6nn]
          linarith
        linarith
      linarith [hE]
    linarith

private lemma abs_pow_two (x : ℝ) : |x| ^ 2 = x ^ 2 := sq_abs x

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs x]
  ring

private lemma abs_pow_six (x : ℝ) : |x| ^ 6 = x ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs x]
  ring

private lemma sin_four_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x ^ 4 - (2 / 3 : ℝ) * x ^ 6 ≤ Real.sin x ^ 4 := by
  let t : ℝ := |x|
  have ht0 : 0 ≤ t := abs_nonneg x
  have ht2le : t ^ 2 ≤ 1 / 4 := sq_bound_half (x := t) (by simpa [t] using hx)
  have hbound := abs_sin_bounds hx
  have hL : t - t ^ 3 / 6 ≤ |Real.sin x| := hbound.1
  have hl_nonneg : 0 ≤ t - t ^ 3 / 6 := by
    have hfac : t - t ^ 3 / 6 = t * (1 - t ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_nonneg ht0 (by linarith [ht2le])
  have hs4_eq : |Real.sin x| ^ 4 = Real.sin x ^ 4 := by
    have h2 : |Real.sin x| ^ 2 = Real.sin x ^ 2 := sq_abs _
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
    ring
  have hpow : (t - t ^ 3 / 6) ^ 4 ≤ |Real.sin x| ^ 4 :=
    pow_le_pow_left₀ hl_nonneg hL 4
  have hl2_ge : t ^ 2 - t ^ 4 / 3 ≤ (t - t ^ 3 / 6) ^ 2 := by
    have hE : (t - t ^ 3 / 6) ^ 2 = t ^ 2 - t ^ 4 / 3 + t ^ 6 / 36 := by ring
    linarith [hE, pow_nonneg ht0 6]
  have hl2_nn : 0 ≤ t ^ 2 - t ^ 4 / 3 := by
    have hfac : t ^ 2 - t ^ 4 / 3 = t ^ 2 * (1 - t ^ 2 / 3) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg t) (by linarith [ht2le])
  have hsqmono : (t ^ 2 - t ^ 4 / 3) ^ 2 ≤ ((t - t ^ 3 / 6) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hl2_nn hl2_ge 2
  have hpoly : t ^ 4 - (2 / 3 : ℝ) * t ^ 6 ≤ (t ^ 2 - t ^ 4 / 3) ^ 2 := by
    have hE : (t ^ 2 - t ^ 4 / 3) ^ 2 = t ^ 4 - (2 / 3 : ℝ) * t ^ 6 + t ^ 8 / 9 := by ring
    linarith [hE, pow_nonneg ht0 8]
  have hl4_ge : t ^ 4 - (2 / 3 : ℝ) * t ^ 6 ≤ (t - t ^ 3 / 6) ^ 4 := by
    calc
      t ^ 4 - (2 / 3 : ℝ) * t ^ 6 ≤ (t ^ 2 - t ^ 4 / 3) ^ 2 := hpoly
      _ ≤ ((t - t ^ 3 / 6) ^ 2) ^ 2 := hsqmono
      _ = (t - t ^ 3 / 6) ^ 4 := by ring
  have hres : t ^ 4 - (2 / 3 : ℝ) * t ^ 6 ≤ |Real.sin x| ^ 4 := by
    linarith [hpow, hl4_ge]
  dsimp only [t] at hres
  rw [hs4_eq, abs_pow_four x, abs_pow_six x] at hres
  exact hres

private lemma sin_six_upper {x : ℝ} (_hx : |x| ≤ 1 / 2) :
    Real.sin x ^ 6 ≤ x ^ 6 := by
  have h : |Real.sin x| ^ 6 ≤ |x| ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg (Real.sin x)) Real.abs_sin_le_abs 6
  have hs6 : |Real.sin x| ^ 6 = Real.sin x ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs _]
    ring
  rwa [hs6, abs_pow_six x] at h

private lemma cos_sin_upper {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.cos (Real.sin x) ≤ 1 - x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 := by
  let s : ℝ := Real.sin x
  have hg4 : 0 ≤ g4 s := g4_nonneg s
  unfold g4 at hg4
  have hcos_le : Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by linarith
  have hsq := sin_sq_bounds hx
  have hs2_ge : x ^ 2 - x ^ 4 / 3 ≤ s ^ 2 := by
    have h := hsq.1
    rwa [abs_pow_two x, abs_pow_four x] at h
  have hs4_le : s ^ 4 ≤ x ^ 4 := by
    have h : |s| ^ 4 ≤ |x| ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg s) Real.abs_sin_le_abs 4
    have h1 : |s| ^ 4 = s ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs s]; ring
    rwa [h1, abs_pow_four x] at h
  linarith

private lemma cos_sin_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 - x ^ 2 / 2 + (5 / 24 : ℝ) * x ^ 4 - (127 / 240 : ℝ) * x ^ 6 ≤
      Real.cos (Real.sin x) := by
  let s : ℝ := Real.sin x
  have hg6 : 0 ≤ g6 s := g6_nonneg s
  unfold g6 at hg6
  have hcos_ge : 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 ≤ Real.cos s := by linarith
  have hsq := sin_sq_bounds hx
  have hs2_le : s ^ 2 ≤ x ^ 2 - x ^ 4 / 3 + x ^ 6 := by
    have h := hsq.2
    rwa [abs_pow_two x, abs_pow_four x, abs_pow_six x] at h
  have hs4_ge : x ^ 4 - (2 / 3 : ℝ) * x ^ 6 ≤ s ^ 4 := sin_four_lower hx
  have hs6_le : s ^ 6 ≤ x ^ 6 := sin_six_upper hx
  linarith

private lemma num7_upper {x : ℝ} (hx : |x| ≤ 1 / 2) :
    num7 x ≤ x ^ 4 / 3 + x ^ 6 := by
  unfold num7
  have hcu := cos_sin_upper hx
  have hsl := sqrt_lower hx
  linarith

private lemma num7_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x ^ 4 / 3 - x ^ 6 ≤ num7 x := by
  unfold num7
  have hcl := cos_sin_lower hx
  have hsu := sqrt_upper hx
  have hx6nn : 0 ≤ x ^ 6 := by positivity
  linarith

private lemma num7_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |num7 x - x ^ 4 / 3| ≤ x ^ 6 := by
  have h1 := num7_upper hx
  have h2 := num7_lower hx
  have hx6nn : 0 ≤ x ^ 6 := by positivity
  rw [abs_le]
  constructor <;> linarith

private lemma limitExpr7_four (x : ℝ) : limitExpr7 4 x = num7 x / x ^ 4 := by
  unfold limitExpr7
  rw [Real.rpow_eq_pow]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma ratio_rpow_pos {x a : ℝ} (hx : 0 < x) :
    x ^ 4 / Real.rpow x a = Real.rpow x (4 - a) := by
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
  rw [← Real.rpow_natCast x 4]
  rw [← Real.rpow_sub hx ((4 : ℕ) : ℝ) a]
  norm_num

private lemma rpow_sub_four_mul {x a : ℝ} (hx : 0 < x) :
    Real.rpow x (a - 4) * x ^ 4 = Real.rpow x a := by
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
  rw [← Real.rpow_natCast x 4]
  rw [← Real.rpow_add hx (a - 4) ((4 : ℕ) : ℝ)]
  norm_num

private lemma rpow_pos_real {x : ℝ} (hx : 0 < x) (a : ℝ) : 0 < Real.rpow x a := by
  rw [Real.rpow_eq_pow]
  exact Real.rpow_pos_of_pos hx a

private lemma tendsto_rpow_pos_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.rpow x c) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hneg : Tendsto (fun x : ℝ => Real.rpow x (-c)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := tendsto_rpow_neg_nhdsGT_zero (y := -c) (by linarith : -c < 0)
    simpa [Real.rpow_eq_pow] using h
  have hinv := hneg.inv_tendsto_atTop
  have heq : (fun x : ℝ => (Real.rpow x (-c))⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x : ℝ => Real.rpow x c := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
    rw [Real.rpow_neg (le_of_lt hx) c, inv_inv]
  exact hinv.congr' heq

private lemma tendsto_const_sub_sq_nhdsNE (c : ℝ) :
    Tendsto (fun x : ℝ => c - x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  have hcont : Continuous (fun x : ℝ => c - x ^ 2) := by fun_prop
  have h := hcont.tendsto (0 : ℝ)
  simpa using h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))

private lemma tendsto_const_add_sq_nhdsNE (c : ℝ) :
    Tendsto (fun x : ℝ => c + x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  have hcont : Continuous (fun x : ℝ => c + x ^ 2) := by fun_prop
  have h := hcont.tendsto (0 : ℝ)
  simpa using h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))

private lemma tendsto_limitExpr_four :
    Tendsto (fun x : ℝ => limitExpr7 4 x) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 3 : ℝ))) := by
  have hmem0 : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hmem : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds hmem0
  have hev_small : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 / 2 := by
    filter_upwards [hmem] with x hx
    exact abs_le.mpr ⟨hx.1, hx.2⟩
  have hev_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx
  have hlow_tend : Tendsto (fun x : ℝ => (1 / 3 : ℝ) - x ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (1 / 3 : ℝ)) := tendsto_const_sub_sq_nhdsNE (1 / 3)
  have hhigh_tend : Tendsto (fun x : ℝ => (1 / 3 : ℝ) + x ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (1 / 3 : ℝ)) := tendsto_const_add_sq_nhdsNE (1 / 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend
  · filter_upwards [hev_ne, hev_small] with x hxne hxsmall
    have hb := num7_bound hxsmall
    have hx4pos : 0 < x ^ 4 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
      exact pow_pos (sq_pos_of_ne_zero hxne) 2
    have h2 := num7_lower hxsmall
    rw [limitExpr7_four]
    rw [le_div_iff₀ hx4pos]
    calc
      ((1 / 3 : ℝ) - x ^ 2) * x ^ 4 = x ^ 4 / 3 - x ^ 6 := by ring
      _ ≤ num7 x := h2
  · filter_upwards [hev_ne, hev_small] with x hxne hxsmall
    have h1 := num7_upper hxsmall
    have hx4pos : 0 < x ^ 4 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
      exact pow_pos (sq_pos_of_ne_zero hxne) 2
    rw [limitExpr7_four]
    rw [div_le_iff₀ hx4pos]
    calc
      num7 x ≤ x ^ 4 / 3 + x ^ 6 := h1
      _ = ((1 / 3 : ℝ) + x ^ 2) * x ^ 4 := by ring

private lemma tendsto_limitExpr_four_nhdsGT :
    Tendsto (fun x : ℝ => limitExpr7 4 x) (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 3 : ℝ))) :=
  tendsto_limitExpr_four.mono_left (nhdsGT_le_nhdsNE 0)

private lemma eventual_small_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ 1 / 2 := by
  have hmem := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hmem] with x hx
  exact ⟨hx.1, le_of_lt hx.2⟩

private lemma not_tendsto_of_a_lt_four {a b : ℝ} (ha : a < 4) (hb : b ≠ 0)
    (hT : Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[≠] (0 : ℝ)) (𝓝 b)) : False := by
  have hTpos : Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[>] (0 : ℝ)) (𝓝 b) :=
    hT.mono_left (nhdsGT_le_nhdsNE 0)
  have hc : 0 < 4 - a := by linarith
  have hpow : Tendsto (fun x : ℝ => Real.rpow x (4 - a)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_rpow_pos_nhdsGT_zero hc
  have hfac : Tendsto (fun x : ℝ => (1 / 3 : ℝ) + x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
    have hcont : Continuous (fun x : ℝ => (1 / 3 : ℝ) + x ^ 2) := by fun_prop
    have h := hcont.tendsto (0 : ℝ)
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hupper : Tendsto (fun x : ℝ => Real.rpow x (4 - a) * ((1 / 3 : ℝ) + x ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hmul := hpow.mul hfac
    simpa using hmul
  have hlim0 : Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [eventual_small_pos] with x hx
      have hx0 : 0 < x := hx.1
      have hxsmall : |x| ≤ 1 / 2 := by
        rw [abs_of_pos hx0]
        exact hx.2
      have hx4pos : 0 < x ^ 4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
        exact pow_pos (sq_pos_of_ne_zero hx0.ne') 2
      have hnonneg : 0 ≤ num7 x := by
        have h2 := num7_lower hxsmall
        have hx2le : x ^ 2 ≤ 1 / 4 := sq_bound_half hxsmall
        have hfac2 : x ^ 4 / 3 - x ^ 6 = x ^ 4 * (1 / 3 - x ^ 2) := by ring
        have hpos : 0 < x ^ 4 * (1 / 3 - x ^ 2) := mul_pos hx4pos (by linarith)
        linarith [h2, hfac2, hpos]
      have hdenpos : 0 < Real.rpow x a := Real.rpow_pos_of_pos hx0 a
      exact div_nonneg hnonneg hdenpos.le
    · filter_upwards [eventual_small_pos] with x hx
      have hx0 : 0 < x := hx.1
      have hxsmall : |x| ≤ 1 / 2 := by
        rw [abs_of_pos hx0]
        exact hx.2
      have h1 := num7_upper hxsmall
      have hdenpos : 0 < Real.rpow x a := rpow_pos_real hx0 a
      unfold limitExpr7
      calc
        num7 x / Real.rpow x a ≤ (x ^ 4 / 3 + x ^ 6) / Real.rpow x a :=
          div_le_div_of_nonneg_right h1 hdenpos.le
        _ = ((1 / 3 : ℝ) + x ^ 2) * (x ^ 4 / Real.rpow x a) := by
          field_simp [hdenpos.ne']
        _ = ((1 / 3 : ℝ) + x ^ 2) * Real.rpow x (4 - a) := by
          rw [ratio_rpow_pos hx0]
        _ = Real.rpow x (4 - a) * ((1 / 3 : ℝ) + x ^ 2) := by ring
  have hb0 : b = 0 := tendsto_nhds_unique hTpos hlim0
  exact hb hb0

private lemma not_tendsto_of_four_lt_a {a b : ℝ} (ha : 4 < a) (hb : b ≠ 0)
    (hT : Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[≠] (0 : ℝ)) (𝓝 b)) : False := by
  have hTpos : Tendsto (fun x : ℝ => limitExpr7 a x) (𝓝[>] (0 : ℝ)) (𝓝 b) :=
    hT.mono_left (nhdsGT_le_nhdsNE 0)
  have hrlim : Tendsto (fun x : ℝ => (limitExpr7 a x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 b⁻¹) :=
    hTpos.inv₀ hb
  have hc : 0 < a - 4 := by linarith
  have hpow : Tendsto (fun x : ℝ => Real.rpow x (a - 4)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_rpow_pos_nhdsGT_zero hc
  have hupper : Tendsto (fun x : ℝ => (12 : ℝ) * Real.rpow x (a - 4))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (12 : ℝ))).mul hpow
  have hr0 : Tendsto (fun x : ℝ => (limitExpr7 a x)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [eventual_small_pos] with x hx
      have hx0 : 0 < x := hx.1
      have hxsmall : |x| ≤ 1 / 2 := by
        rw [abs_of_pos hx0]
        exact hx.2
      have h2 := num7_lower hxsmall
      have hx4pos : 0 < x ^ 4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
        exact pow_pos (sq_pos_of_ne_zero hx0.ne') 2
      have hx2le : x ^ 2 ≤ 1 / 4 := sq_bound_half hxsmall
      have hnumpos : 0 < num7 x := by
        have hfac2 : x ^ 4 / 3 - x ^ 6 = x ^ 4 * (1 / 3 - x ^ 2) := by ring
        have hpos : 0 < x ^ 4 * (1 / 3 - x ^ 2) := mul_pos hx4pos (by linarith)
        linarith [h2, hfac2, hpos]
      have hdenpos : 0 < Real.rpow x a := rpow_pos_real hx0 a
      unfold limitExpr7
      exact inv_nonneg.mpr (div_nonneg hnumpos.le hdenpos.le)
    · filter_upwards [eventual_small_pos] with x hx
      have hx0 : 0 < x := hx.1
      have hxsmall : |x| ≤ 1 / 2 := by
        rw [abs_of_pos hx0]
        exact hx.2
      have h2 := num7_lower hxsmall
      have hx4pos : 0 < x ^ 4 := by
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
        exact pow_pos (sq_pos_of_ne_zero hx0.ne') 2
      have hx2le : x ^ 2 ≤ 1 / 4 := sq_bound_half hxsmall
      have hnumpos : 0 < num7 x := by
        have hfac2 : x ^ 4 / 3 - x ^ 6 = x ^ 4 * (1 / 3 - x ^ 2) := by ring
        have hpos : 0 < x ^ 4 * (1 / 3 - x ^ 2) := mul_pos hx4pos (by linarith)
        linarith [h2, hfac2, hpos]
      have hdenpos : 0 < Real.rpow x a := rpow_pos_real hx0 a
      have h12 : x ^ 4 / 12 ≤ num7 x := by
        have hlow : x ^ 4 * (1 / 3 - x ^ 2) ≤ num7 x := by
          have hfac2 : x ^ 4 / 3 - x ^ 6 = x ^ 4 * (1 / 3 - x ^ 2) := by ring
          linarith [h2, hfac2]
        have hge : (1 / 12 : ℝ) ≤ 1 / 3 - x ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hge hx4pos.le
        calc
          x ^ 4 / 12 = x ^ 4 * (1 / 12) := by ring
          _ ≤ x ^ 4 * (1 / 3 - x ^ 2) := hmul
          _ ≤ num7 x := hlow
      unfold limitExpr7
      rw [inv_div]
      rw [div_le_iff₀ hnumpos]
      calc
        Real.rpow x a = (12 : ℝ) * Real.rpow x (a - 4) * (x ^ 4 / 12) := by
          have heq : (12 : ℝ) * Real.rpow x (a - 4) * (x ^ 4 / 12) =
              Real.rpow x (a - 4) * x ^ 4 := by ring
          rw [heq, rpow_sub_four_mul hx0]
        _ ≤ (12 : ℝ) * Real.rpow x (a - 4) * num7 x :=
          mul_le_mul_of_nonneg_left h12
            (mul_nonneg (by norm_num) (rpow_pos_real hx0 (a - 4)).le)
  have hinvb0 : (0 : ℝ) = b⁻¹ := tendsto_nhds_unique hr0 hrlim
  exact inv_ne_zero hb hinvb0.symm

theorem p7 : p7_stmt := by
  intro a b hb
  constructor
  · intro hT
    rcases lt_trichotomy a 4 with ha | ha | ha
    · exact (not_tendsto_of_a_lt_four ha hb hT).elim
    · subst ha
      have hb13 : b = 1 / 3 := tendsto_nhds_unique
        (hT.mono_left (nhdsGT_le_nhdsNE 0)) tendsto_limitExpr_four_nhdsGT
      exact ⟨rfl, hb13⟩
    · exact (not_tendsto_of_four_lt_a ha hb hT).elim
  · rintro ⟨rfl, rfl⟩
    exact tendsto_limitExpr_four

end

end awesome_exams.ma127.final.y2020_spring.p7
