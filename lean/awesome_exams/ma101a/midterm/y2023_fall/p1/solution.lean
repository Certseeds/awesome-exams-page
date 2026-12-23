module

public import awesome_exams.ma101a.midterm.y2023_fall.p1.statement

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2023_fall.p1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  change Tendsto (fun x : ℝ => (Real.sqrt x - 8) / (x ^ (1/3:ℝ) - 4))
    (𝓝[≠] 64) (𝓝 3)
  have h64 : (64:ℝ) ^ ((6:ℝ)⁻¹) = 2 := by
    have h1 : (64:ℝ) = (2:ℝ) ^ (6:ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (6:ℝ) ((6:ℝ)⁻¹)]
    norm_num
  have hg_cont : ContinuousAt (fun x : ℝ => x ^ (1/6:ℝ)) 64 :=
    Real.continuousAt_rpow_const 64 (1/6:ℝ) (Or.inl (by norm_num))
  have hg_lim : Tendsto (fun x : ℝ => x ^ (1/6:ℝ)) (𝓝 64) (𝓝 2) := by
    have h := hg_cont.tendsto
    simpa [h64] using h
  have hpos : ∀ᶠ x : ℝ in 𝓝[≠] 64, 0 < x := by
    exact nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 64))
  have h_ne : ∀ᶠ x : ℝ in 𝓝[≠] 64, x ^ (1/6:ℝ) ≠ 2 := by
    filter_upwards [hpos, self_mem_nhdsWithin] with x hxpos hxne hg2
    apply hxne
    have h := Real.rpow_mul (le_of_lt hxpos) (1/6:ℝ) (6:ℝ)
    rw [show (1/6:ℝ)*6 = 1 by norm_num, Real.rpow_one] at h
    rw [hg2] at h
    norm_num at h
    exact h
  have h_eq : (fun x : ℝ => (Real.sqrt x - 8) / (x ^ (1/3:ℝ) - 4))
      =ᶠ[𝓝[≠] 64]
        (fun x : ℝ => ((x ^ (1/6:ℝ)) ^ (2:ℕ) + 2 * x ^ (1/6:ℝ) + 4) /
          (x ^ (1/6:ℝ) + 2)) := by
    filter_upwards [hpos, h_ne] with x hxpos hne
    have hsqrt : Real.sqrt x = (x ^ (1/6:ℝ)) ^ (3:ℕ) := by
      rw [Real.sqrt_eq_rpow]
      have h := Real.rpow_mul (le_of_lt hxpos) (1/6:ℝ) (3:ℝ)
      rw [show (1/6:ℝ)*3 = 1/2 by norm_num] at h
      rw [Real.rpow_ofNat] at h
      exact h
    have hrpow3 : x ^ (1/3:ℝ) = (x ^ (1/6:ℝ)) ^ (2:ℕ) := by
      have h := Real.rpow_mul (le_of_lt hxpos) (1/6:ℝ) (2:ℝ)
      rw [show (1/6:ℝ)*2 = 1/3 by norm_num] at h
      rw [Real.rpow_ofNat] at h
      exact h
    have htpos : 0 < x ^ (1/6:ℝ) := Real.rpow_pos_of_pos hxpos (1/6)
    rw [hsqrt, hrpow3]
    have hnum : (x ^ (1/6:ℝ)) ^ (3:ℕ) - 8 =
        ((x ^ (1/6:ℝ)) - 2) *
          ((x ^ (1/6:ℝ)) ^ (2:ℕ) + 2 * x ^ (1/6:ℝ) + 4) := by ring
    have hden : (x ^ (1/6:ℝ)) ^ (2:ℕ) - 4 =
        ((x ^ (1/6:ℝ)) - 2) * (x ^ (1/6:ℝ) + 2) := by ring
    rw [hnum, hden]
    have h1 : x ^ (1/6:ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : x ^ (1/6:ℝ) + 2 ≠ 0 := by linarith
    field_simp
  have hT : Tendsto (fun x : ℝ => x ^ (1/6:ℝ)) (𝓝[≠] 64) (𝓝 2) :=
    hg_lim.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto
      (fun x : ℝ => (x ^ (1/6:ℝ)) ^ (2:ℕ) + 2 * x ^ (1/6:ℝ) + 4)
      (𝓝[≠] 64) (𝓝 12) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ (1/6:ℝ)) ^ (2:ℕ)) (𝓝[≠] 64)
        (𝓝 ((2:ℝ) ^ (2:ℕ))) := hT.pow 2
    have h2 : Tendsto (fun x : ℝ => 2 * x ^ (1/6:ℝ)) (𝓝[≠] 64) (𝓝 (2 * 2)) :=
      hT.const_mul 2
    have h3 : Tendsto (fun x : ℝ => (4:ℝ)) (𝓝[≠] 64) (𝓝 4) := tendsto_const_nhds
    have h := (h1.add h2).add h3
    norm_num at h ⊢
    exact h
  have hden_lim : Tendsto (fun x : ℝ => x ^ (1/6:ℝ) + 2) (𝓝[≠] 64) (𝓝 4) := by
    have h : Tendsto (fun x : ℝ => (2:ℝ)) (𝓝[≠] 64) (𝓝 2) := tendsto_const_nhds
    have := hT.add h
    norm_num at this ⊢
    exact this
  have h_rhs : Tendsto
      (fun x : ℝ => ((x ^ (1/6:ℝ)) ^ (2:ℕ) + 2 * x ^ (1/6:ℝ) + 4) /
        (x ^ (1/6:ℝ) + 2))
      (𝓝[≠] 64) (𝓝 3) := by
    have h := hnum_lim.div hden_lim (by norm_num : (4:ℝ) ≠ 0)
    norm_num at h ⊢
    exact h
  exact Filter.Tendsto.congr' h_eq.symm h_rhs

theorem p1_2 : p1_2_stmt := by
  have htan : HasDerivAt Real.tan (1 / Real.cos 0 ^ 2) 0 :=
    Real.hasDerivAt_tan (by simp)
  have hcos : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
  have hu : HasDerivAt (fun x : ℝ => Real.tan x + Real.cos x) 1 0 := by
    have h := htan.add hcos
    have h' : HasDerivAt (fun x : ℝ => Real.tan x + Real.cos x)
        (1 / Real.cos 0 ^ 2 + -Real.sin 0) 0 := by
      convert h using 1
    convert h' using 1
    simp [Real.cos_zero]
  have hu0 : Real.tan 0 + Real.cos 0 ≠ 0 := by simp
  have hG : HasDerivAt (fun x : ℝ => Real.log (Real.tan x + Real.cos x)) 1 0 := by
    have h := hu.log hu0
    simpa [Real.tan_zero, Real.cos_zero] using h
  have hslope : Tendsto (fun t : ℝ => Real.log (Real.tan t + Real.cos t) / t)
      (𝓝[≠] 0) (𝓝 1) := by
    have h := hG.tendsto_slope_zero
    refine h.congr ?_
    intro t
    simp [Real.tan_zero, Real.cos_zero, Real.log_one, smul_eq_mul, div_eq_inv_mul]
  have h_inv_0 : Tendsto (fun n : ℕ => (1:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h_inv_ne : ∀ᶠ n : ℕ in atTop, (1:ℝ) / (n:ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    exact one_div_ne_zero hn0
  have h_inv : Tendsto (fun n : ℕ => (1:ℝ) / (n:ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h_inv_0, h_inv_ne⟩
  have hcomp : Tendsto
      (fun n : ℕ => Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) / (1/(n:ℝ)))
      atTop (𝓝 1) :=
    hslope.comp h_inv
  have hcomp2 : Tendsto
      (fun n : ℕ => Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) * (n:ℝ))
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ => Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) / (1/(n:ℝ)))
        =ᶠ[atTop]
          (fun n : ℕ => Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) * (n:ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n:ℝ) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    exact Filter.Tendsto.congr' heq hcomp
  have hu_seq : Tendsto
      (fun n : ℕ => Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) atTop (𝓝 1) := by
    have hcont : Tendsto (fun x : ℝ => Real.tan x + Real.cos x) (𝓝 0) (𝓝 1) := by
      have h := hu.continuousAt.tendsto
      simpa [Real.tan_zero, Real.cos_zero] using h
    exact hcont.comp h_inv_0
  have h_pos_seq : ∀ᶠ n : ℕ in atTop,
      0 < Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ)) :=
    hu_seq.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
  have heq_rpow :
      (fun n : ℕ => Real.rpow (Real.tan (1 / (n : ℝ)) + Real.cos (1 / (n : ℝ))) (n : ℝ))
      =ᶠ[atTop]
        (fun n : ℕ => Real.exp
          (Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) * (n:ℝ))) := by
    filter_upwards [h_pos_seq] with n hn
    exact Real.rpow_def_of_pos hn (n:ℝ)
  have hexp_lim : Tendsto
      (fun n : ℕ => Real.exp
        (Real.log (Real.tan (1/(n:ℝ)) + Real.cos (1/(n:ℝ))) * (n:ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
    have h : Tendsto Real.exp (𝓝 (1:ℝ)) (𝓝 (Real.exp 1)) :=
      (Real.continuous_exp.continuousAt (x := 1)).tendsto
    exact h.comp hcomp2
  exact Filter.Tendsto.congr' heq_rpow.symm hexp_lim

theorem p1_3 : p1_3_stmt := by
  change Tendsto (fun x : ℝ => (x + 1) ^ (1/3:ℝ) - (x - 1) ^ (1/3:ℝ)) atTop (𝓝 0)
  have hx1 : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hinner1 : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have hinner2 : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    have h := tendsto_id.atTop_add (tendsto_const_nhds (x := (-1:ℝ)))
    simpa [sub_eq_add_neg] using h
  have ha_top : Tendsto (fun x : ℝ => (x + 1) ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hinner1
  have hb_top : Tendsto (fun x : ℝ => (x - 1) ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hinner2
  have h_big : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ ((x+1)^(1/3:ℝ))^(3:ℕ) = x+1 ∧ ((x-1)^(1/3:ℝ))^(3:ℕ) = x-1 := by
    filter_upwards [hx1] with x hx
    refine ⟨hx, ?_, ?_⟩
    · have h := Real.rpow_mul (by linarith : (0:ℝ) ≤ x + 1) (1/3:ℝ) (3:ℝ)
      rw [show (1/3:ℝ)*3 = 1 by norm_num, Real.rpow_one] at h
      rw [Real.rpow_ofNat] at h
      exact h.symm
    · have h := Real.rpow_mul (by linarith : (0:ℝ) ≤ x - 1) (1/3:ℝ) (3:ℝ)
      rw [show (1/3:ℝ)*3 = 1 by norm_num, Real.rpow_one] at h
      rw [Real.rpow_ofNat] at h
      exact h.symm
  have h_eq : (fun x : ℝ => (x + 1) ^ (1/3:ℝ) - (x - 1) ^ (1/3:ℝ))
      =ᶠ[atTop]
        (fun x : ℝ => 2 /
          (((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
            ((x-1)^(1/3:ℝ))^(2:ℕ))) := by
    filter_upwards [h_big] with x hxbig
    rcases hxbig with ⟨hx, ha3, hb3⟩
    have hposa : 0 < (x + 1) ^ (1/3:ℝ) :=
      Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x + 1) (1/3)
    have hposb : 0 < (x - 1) ^ (1/3:ℝ) :=
      Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x - 1) (1/3)
    have hmul : (((x + 1) ^ (1/3:ℝ)) - ((x - 1) ^ (1/3:ℝ))) *
        (((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
          ((x-1)^(1/3:ℝ))^(2:ℕ)) = 2 := by
      have hident : (((x + 1) ^ (1/3:ℝ)) - ((x - 1) ^ (1/3:ℝ))) *
          (((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
            ((x-1)^(1/3:ℝ))^(2:ℕ))
          = ((x+1)^(1/3:ℝ))^(3:ℕ) - ((x-1)^(1/3:ℝ))^(3:ℕ) := by ring
      rw [hident, ha3, hb3]
      ring
    have hdenpos : 0 < ((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
        ((x-1)^(1/3:ℝ))^(2:ℕ) := by
      have h1 := pow_pos hposa 2
      have h2 := mul_pos hposa hposb
      have h3 := pow_pos hposb 2
      linarith
    exact (eq_div_iff (ne_of_gt hdenpos)).mpr hmul
  have hden_top : Tendsto
      (fun x : ℝ => ((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
        ((x-1)^(1/3:ℝ))^(2:ℕ)) atTop atTop := by
    have hb1 : ∀ᶠ x : ℝ in atTop, 1 ≤ (x - 1) ^ (1/3:ℝ) :=
      hb_top.eventually (eventually_ge_atTop 1)
    have ha0 : ∀ᶠ x : ℝ in atTop, 0 ≤ (x + 1) ^ (1/3:ℝ) := by
      filter_upwards [hx1] with x hx
      exact le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x + 1) (1/3))
    have hev : ∀ᶠ x : ℝ in atTop, (x - 1) ^ (1/3:ℝ) ≤
        ((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
          ((x-1)^(1/3:ℝ))^(2:ℕ) := by
      filter_upwards [hb1, ha0] with x hb1x ha0x
      have hb0 : 0 ≤ (x - 1) ^ (1/3:ℝ) := by linarith
      have hsq1 : 0 ≤ ((x+1)^(1/3:ℝ))^(2:ℕ) := sq_nonneg _
      have hprod : 0 ≤ ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) := mul_nonneg ha0x hb0
      have hb2 : 0 ≤ ((x-1)^(1/3:ℝ)) * ((x-1)^(1/3:ℝ) - 1) :=
        mul_nonneg hb0 (by linarith)
      have hsq2 : ((x-1)^(1/3:ℝ))^(2:ℕ) = ((x-1)^(1/3:ℝ)) * ((x-1)^(1/3:ℝ)) := by ring
      linarith
    exact tendsto_atTop_mono' atTop hev hb_top
  have h_rhs : Tendsto
      (fun x : ℝ => 2 /
        (((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
          ((x-1)^(1/3:ℝ))^(2:ℕ))) atTop (𝓝 0) := by
    have h := Filter.Tendsto.div_atTop (f := fun _ : ℝ => (2:ℝ))
      (g := fun x : ℝ => ((x+1)^(1/3:ℝ))^(2:ℕ) + ((x+1)^(1/3:ℝ))*((x-1)^(1/3:ℝ)) +
        ((x-1)^(1/3:ℝ))^(2:ℕ))
      (tendsto_const_nhds (x := (2:ℝ))) hden_top
    exact h
  exact Filter.Tendsto.congr' h_eq.symm h_rhs

theorem p1_4 : p1_4_stmt := by
  have hH : HasDerivAt (fun x : ℝ => Real.exp (x * Real.log 2)) (Real.log 2) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => x * Real.log 2) (Real.log 2) 0 := by
      have h := (hasDerivAt_id (0:ℝ)).mul_const (Real.log 2)
      simpa using h
    have h := hlin.exp
    simpa [Real.exp_zero] using h
  have hEqF : (fun x : ℝ => Real.rpow 2 x) =ᶠ[𝓝 0]
      (fun x : ℝ => Real.exp (x * Real.log 2)) := by
    filter_upwards with x
    change (2:ℝ) ^ x = Real.exp (x * Real.log 2)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hF : HasDerivAt (fun x : ℝ => Real.rpow 2 x) (Real.log 2) 0 :=
    hH.congr_of_eventuallyEq hEqF
  have h2x : Tendsto (fun x : ℝ => (Real.rpow 2 x - 1) / x) (𝓝[≠] 0)
      (𝓝 (Real.log 2)) := by
    have h := hF.tendsto_slope_zero
    refine h.congr ?_
    intro t
    simp [Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]
  have htan : Tendsto (fun x : ℝ => Real.tan x / x) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_tan_div_nhdsNE_zero
  have hsin : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have hsum : Tendsto
      (fun x : ℝ => ((Real.rpow 2 x - 1)/x) * (Real.tan x / x) +
        2 * (Real.sin x / x)^2)
      (𝓝[≠] 0) (𝓝 (2 + Real.log 2)) := by
    have hprod := h2x.mul htan
    have hsq : Tendsto (fun x : ℝ => (Real.sin x / x)^2) (𝓝[≠] 0) (𝓝 (1^2)) :=
      hsin.pow 2
    have h2sq : Tendsto (fun x : ℝ => 2 * (Real.sin x / x)^2) (𝓝[≠] 0) (𝓝 (2 * 1^2)) :=
      hsq.const_mul 2
    have h := hprod.add h2sq
    have hsimp : Real.log 2 * 1 + 2 * 1 ^ 2 = 2 + Real.log 2 := by ring
    rw [hsimp] at h
    exact h
  have heq : (fun x : ℝ => ((Real.rpow 2 x - 1) * Real.tan x + 2 * Real.sin x ^ 2) / x ^ 2)
      =ᶠ[𝓝[≠] 0]
        (fun x : ℝ => ((Real.rpow 2 x - 1)/x) * (Real.tan x / x) +
          2 * (Real.sin x / x)^2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    field_simp
  exact Filter.Tendsto.congr' heq.symm hsum

private lemma f_eq_exp_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    f x = Real.exp (|x| / x) := by
  have hbase : Tendsto (fun n : ℕ => (1 + |x| / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp |x|)) :=
    Real.tendsto_one_add_div_pow_exp |x|
  have hrpow_cont : ContinuousAt (fun y : ℝ => Real.rpow y (1 / x)) (Real.exp |x|) :=
    Real.continuousAt_rpow_const (Real.exp |x|) (1 / x) (Or.inl (Real.exp_pos |x|).ne')
  have hlim : Tendsto (fun n : ℕ => Real.rpow ((1 + |x| / (n : ℝ)) ^ n) (1 / x))
      atTop (𝓝 (Real.rpow (Real.exp |x|) (1 / x))) :=
    hrpow_cont.tendsto.comp hbase
  have hval : Real.rpow (Real.exp |x|) (1 / x) = Real.exp (|x| / x) := by
    change (Real.exp |x|) ^ (1 / x) = Real.exp (|x| / x)
    rw [Real.rpow_def_of_pos (Real.exp_pos |x|), Real.log_exp]
    congr 1
    ring
  rw [hval] at hlim
  have heq : (fun n : ℕ => Real.rpow ((1 + |x| / (n : ℝ)) ^ n) (1 / x))
      =ᶠ[atTop] (fun n : ℕ => Real.rpow (1 + |x| / (n : ℝ)) ((n : ℝ) / x)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change ((1 + |x| / (n : ℝ)) ^ n) ^ (1 / x) = (1 + |x| / (n : ℝ)) ^ ((n : ℝ) / x)
    have hpos : 0 ≤ 1 + |x| / (n : ℝ) := by positivity
    rw [← Real.rpow_natCast (1 + |x| / (n : ℝ)) n, ← Real.rpow_mul hpos]
    congr 1
    ring
  exact (hlim.congr' heq).limUnder_eq

theorem p1_5 : p1_5_stmt := by
  constructor
  · have heq : f =ᶠ[𝓝[>] 0] (fun _ : ℝ => Real.exp 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [f_eq_exp_of_ne_zero (ne_of_gt hx), abs_of_pos hx, div_self (ne_of_gt hx)]
    have hconst : Tendsto (fun _ : ℝ => Real.exp 1) (𝓝[>] 0) (𝓝 (Real.exp 1)) :=
      tendsto_const_nhds
    exact Filter.Tendsto.congr' heq.symm hconst
  · have heq : f =ᶠ[𝓝[<] 0] (fun _ : ℝ => Real.exp (-1)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [f_eq_exp_of_ne_zero (ne_of_lt hx), abs_of_neg hx]
      have hxne : x ≠ 0 := ne_of_lt hx
      field_simp
    have hconst : Tendsto (fun _ : ℝ => Real.exp (-1)) (𝓝[<] 0)
        (𝓝 (Real.exp (-1))) := tendsto_const_nhds
    exact Filter.Tendsto.congr' heq.symm hconst

theorem p1_6 : p1_6_stmt := by
  have hlin1 : HasDerivAt (fun x : ℝ => x + 2) 1 1 := by
    have h := (hasDerivAt_id (1:ℝ)).add_const (2:ℝ)
    simpa using h
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (1 / (1 + 1)) 1 := by
    have hadd : HasDerivAt (fun x : ℝ => x + 1) 1 1 := by
      have h := (hasDerivAt_id (1:ℝ)).add_const (1:ℝ)
      simpa using h
    exact hadd.log (by norm_num : (1:ℝ) + 1 ≠ 0)
  have hpair : HasDerivAt (fun x : ℝ => (x + 2) * Real.log (x + 1))
      (Real.log 2 + 3 / 2) 1 := by
    have h := hlin1.mul hlog
    convert h using 1
    · have h2 : (1:ℝ) + 1 = 2 := by norm_num
      rw [h2]
      ring
  have h8 : Real.exp ((1 + 2 : ℝ) * Real.log (1 + 1)) = 8 := by
    have harg : (1 + 2 : ℝ) * Real.log (1 + 1) = 3 * Real.log 2 := by
      have h2 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h2]
      norm_num
    rw [harg]
    have h3cast : (3:ℝ) = ↑(3:ℕ) := by norm_num
    rw [h3cast, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hG : HasDerivAt (fun x : ℝ => Real.exp ((x + 2) * Real.log (x + 1)))
      (8 * (Real.log 2 + 3 / 2)) 1 := by
    have h := hpair.exp
    convert h using 1
    rw [h8]
  have hFG : (fun x : ℝ => Real.rpow (x + 1) (x + 2))
      =ᶠ[𝓝 1] (fun x : ℝ => Real.exp ((x + 2) * Real.log (x + 1))) := by
    have hpos : ∀ᶠ x : ℝ in 𝓝 (1:ℝ), 0 < x + 1 := by
      have hmem : Set.Ioi (-1:ℝ) ∈ 𝓝 (1:ℝ) := Ioi_mem_nhds (by norm_num)
      filter_upwards [hmem] with x hx
      change (-1:ℝ) < x at hx
      linarith
    filter_upwards [hpos] with x hx
    change (x + 1) ^ (x + 2) = Real.exp ((x + 2) * Real.log (x + 1))
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  exact hG.congr_of_eventuallyEq hFG

theorem p1_7 : p1_7_stmt := by
  intro x hx
  have hden : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hq : HasDerivAt (fun y : ℝ => y / (1 - y)) (1 / (1 - x)^2) x := by
    have hnum : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hdenf : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have h1 : HasDerivAt (fun y : ℝ => (1:ℝ)) 0 x := hasDerivAt_const x 1
      have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h := h1.sub h2
      convert h using 1
      norm_num
    have hdiv := hnum.div hdenf hden
    convert hdiv using 1
    · field_simp [hden]
      ring
  have harctan : HasDerivAt Real.arctan (1 / (1 + (x / (1 - x))^2)) (x / (1 - x)) :=
    Real.hasDerivAt_arctan (x / (1 - x))
  have hcomp := harctan.comp x hq
  have hfinal : HasDerivAt (fun y : ℝ => Real.arctan (y / (1 - y)))
      ((1 / (1 + (x / (1 - x))^2)) * (1 / (1 - x)^2)) x := by
    convert hcomp using 1
    simp [Function.comp_def]
  convert hfinal using 1
  have hden2 : 1 - 2 * x + 2 * x ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (x - 1/2)]
  field_simp [hden, hden2]
  ring

theorem p1 : p1_stmt :=
  ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7⟩

end

end awesome_exams.ma101a.midterm.y2023_fall.p1
