module

public import awesome_exams.ma117.midterm.y2024_fall.p6.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p6

open Filter Topology

public section

private lemma cbrtR_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cbrtR t = t ^ ((1 : ℝ) / 3) := by
  unfold cbrtR
  rw [ite_eq_left ht]

private lemma cbrtR_of_neg {t : ℝ} (ht : t < 0) :
    cbrtR t = -((-t) ^ ((1 : ℝ) / 3)) := by
  unfold cbrtR
  rw [ite_eq_right (not_le.mpr ht)]

private lemma cbrtR_zero : cbrtR 0 = 0 := by
  unfold cbrtR
  rw [ite_eq_left le_rfl]
  exact Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)

private lemma rpow_third_cube {t : ℝ} (ht : 0 ≤ t) :
    (t ^ ((1 : ℝ) / 3)) ^ 3 = t := by
  rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul ht ((1 : ℝ) / 3) ((3 : ℕ) : ℝ)]
  norm_num

private lemma rpow_third_sq {t : ℝ} (ht : 0 ≤ t) :
    (t ^ ((1 : ℝ) / 3)) ^ 2 = t ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)) 2,
    ← Real.rpow_mul ht ((1 : ℝ) / 3) ((2 : ℕ) : ℝ)]
  norm_num

private lemma cbrtR_cube (t : ℝ) : cbrtR t ^ 3 = t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [cbrtR_of_nonneg ht]
    exact rpow_third_cube ht
  · rw [cbrtR_of_neg ht]
    have hpos : 0 ≤ -t := le_of_lt (neg_pos.mpr ht)
    calc (-((-t) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-t) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = -(-t) := by rw [rpow_third_cube hpos]
      _ = t := by ring

private lemma cbrtR_pos {t : ℝ} (ht : 0 < t) : 0 < cbrtR t := by
  rw [cbrtR_of_nonneg (le_of_lt ht)]
  exact Real.rpow_pos_of_pos ht _

private lemma cbrtR_sq_cube (t : ℝ) : (cbrtR t ^ 2) ^ 3 = t ^ 2 := by
  calc (cbrtR t ^ 2) ^ 3 = (cbrtR t ^ 3) ^ 2 := by ring
    _ = t ^ 2 := by rw [cbrtR_cube]

private lemma eq_of_cube_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 = b ^ 3) : a = b :=
  (pow_left_inj₀ ha hb (by norm_num : (3 : ℕ) ≠ 0)).mp h

private lemma f6_eq_mid {x : ℝ} (hx0 : 0 ≤ x) (hx6 : 0 ≤ 6 - x) :
    f6 x = x ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3) := by
  have hc1 : cbrtR x = x ^ ((1 : ℝ) / 3) := cbrtR_of_nonneg hx0
  have hc2 : cbrtR (6 - x) = (6 - x) ^ ((1 : ℝ) / 3) := cbrtR_of_nonneg hx6
  unfold f6
  rw [hc1, hc2, rpow_third_sq hx0]

private lemma f6_eq_neg {x : ℝ} (hx : x < 0) :
    f6 x = (-x) ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ -x := le_of_lt (neg_pos.mpr hx)
  have h6 : 0 ≤ 6 - x := by linarith
  have hc1 : cbrtR x = -((-x) ^ ((1 : ℝ) / 3)) := cbrtR_of_neg hx
  have hc2 : cbrtR (6 - x) = (6 - x) ^ ((1 : ℝ) / 3) := cbrtR_of_nonneg h6
  unfold f6
  rw [hc1, hc2, neg_sq, rpow_third_sq hx0]

private lemma f6_eq_gt6 {x : ℝ} (hx : 6 < x) :
    f6 x = -(x ^ ((2 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3)) := by
  have hx0 : 0 ≤ x := by linarith
  have h6xneg : 6 - x < 0 := by linarith
  have hc1 : cbrtR x = x ^ ((1 : ℝ) / 3) := cbrtR_of_nonneg hx0
  have hc2 : cbrtR (6 - x) = -((-(6 - x)) ^ ((1 : ℝ) / 3)) := cbrtR_of_neg h6xneg
  have hxsub : -(6 - x) = x - 6 := by ring
  unfold f6
  rw [hc1, hc2, hxsub, rpow_third_sq hx0]
  ring

theorem p6_1 : p6_1_stmt := by
  unfold p6_1_stmt
  have hf0 : f6 0 = 0 := by
    unfold f6
    rw [cbrtR_zero]
    norm_num
  have hmin : IsLocalMin f6 0 := by
    change ∀ᶠ x in 𝓝 (0 : ℝ), f6 0 ≤ f6 x
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with x hx
    rw [hf0]
    unfold f6
    apply mul_nonneg
    · exact sq_nonneg _
    · have h6 : 0 < 6 - x := by linarith [hx.2]
      rw [cbrtR_of_nonneg (le_of_lt h6)]
      exact le_of_lt (Real.rpow_pos_of_pos h6 _)
  have h4pos : 0 < cbrtR 4 := cbrtR_pos (by norm_num)
  have hf4 : f6 4 = 2 * cbrtR 4 := by
    have hL_nonneg : 0 ≤ f6 4 := by
      unfold f6
      rw [show (6 : ℝ) - 4 = 2 by norm_num]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (cbrtR_pos (by norm_num)))
    have hR_nonneg : 0 ≤ 2 * cbrtR 4 := by linarith
    apply eq_of_cube_eq hL_nonneg hR_nonneg
    have hL : (f6 4) ^ 3 = 32 := by
      unfold f6
      rw [show (6 : ℝ) - 4 = 2 by norm_num]
      calc ((cbrtR 4) ^ 2 * cbrtR 2) ^ 3 = ((cbrtR 4) ^ 2) ^ 3 * (cbrtR 2) ^ 3 := by ring
        _ = 4 ^ 2 * 2 := by rw [cbrtR_sq_cube, cbrtR_cube]
        _ = 32 := by norm_num
    have hR : (2 * cbrtR 4) ^ 3 = 32 := by
      calc (2 * cbrtR 4) ^ 3 = 2 ^ 3 * (cbrtR 4) ^ 3 := by ring
        _ = 8 * 4 := by rw [cbrtR_cube]; norm_num
        _ = 32 := by norm_num
    rw [hL, hR]
  have hmax : IsLocalMax f6 4 := by
    change ∀ᶠ x in 𝓝 (4 : ℝ), f6 x ≤ f6 4
    have hmem : Set.Ioo (3 : ℝ) 5 ∈ 𝓝 (4 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with x hx
    rw [hf4]
    have hx0 : 0 < x := by linarith [hx.1]
    have hx6 : x < 6 := by linarith [hx.2]
    have h6x : 0 < 6 - x := by linarith
    have hf6_nonneg : 0 ≤ f6 x := by
      unfold f6
      apply mul_nonneg (sq_nonneg _)
      rw [cbrtR_of_nonneg (le_of_lt h6x)]
      exact le_of_lt (Real.rpow_pos_of_pos h6x _)
    have hR_nonneg : 0 ≤ 2 * cbrtR 4 := by linarith
    have hx_cube : (f6 x) ^ 3 = x ^ 2 * (6 - x) := by
      unfold f6
      calc ((cbrtR x) ^ 2 * cbrtR (6 - x)) ^ 3
          = ((cbrtR x) ^ 2) ^ 3 * (cbrtR (6 - x)) ^ 3 := by ring
        _ = x ^ 2 * (6 - x) := by rw [cbrtR_sq_cube, cbrtR_cube]
    have hR_cube : (2 * cbrtR 4) ^ 3 = 32 := by
      calc (2 * cbrtR 4) ^ 3 = 2 ^ 3 * (cbrtR 4) ^ 3 := by ring
        _ = 8 * 4 := by rw [cbrtR_cube]; norm_num
        _ = 32 := by norm_num
    have hle : (f6 x) ^ 3 ≤ (2 * cbrtR 4) ^ 3 := by
      rw [hx_cube, hR_cube]
      have hnonneg : 0 ≤ (x - 4) ^ 2 * (x + 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith [hnonneg]
    exact (pow_le_pow_iff_left₀ hf6_nonneg hR_nonneg (by norm_num : (3 : ℕ) ≠ 0)).mp hle
  exact ⟨hmin, hf0, hmax, hf4⟩

-- Derivative helpers for `p6_2`

private noncomputable def gMid (x : ℝ) : ℝ :=
  x ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3)

private noncomputable def hMid (x : ℝ) : ℝ :=
  (4 - x) * x ^ ((-1 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3)

private noncomputable def kMid (x : ℝ) : ℝ :=
  -8 * x ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3)

private lemma hasDerivAt_gMid {x : ℝ} (hx0 : 0 < x) (hx6 : x < 6) :
    HasDerivAt gMid (hMid x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2 : HasDerivAt (fun y : ℝ => (6 - y) ^ ((1 : ℝ) / 3))
      (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => 6 - y) (-1) x := (hasDerivAt_id x).const_sub (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1)) (6 - x) :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith : (6 - x) ≠ 0))
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := h1.mul h2
  have hval : (((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) * (6 - x) ^ ((1 : ℝ) / 3) +
      x ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1)) =
      hMid x := by
    rw [show ((2 : ℝ) / 3) - 1 = ((-1 : ℝ) / 3) by norm_num,
      show ((1 : ℝ) / 3) - 1 = ((-2 : ℝ) / 3) by norm_num]
    have hxr : x ^ ((2 : ℝ) / 3) = x ^ ((-1 : ℝ) / 3) * x := by
      rw [← Real.rpow_add_one hx0.ne' ((-1 : ℝ) / 3)]
      norm_num
    have hcr : (6 - x) ^ ((1 : ℝ) / 3) = (6 - x) ^ ((-2 : ℝ) / 3) * (6 - x) := by
      rw [← Real.rpow_add_one (by linarith : (6 - x) ≠ 0) ((-2 : ℝ) / 3)]
      norm_num
    unfold hMid
    rw [hxr, hcr]
    ring_nf
  have hprod' : HasDerivAt gMid
      ((((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) * (6 - x) ^ ((1 : ℝ) / 3) +
        x ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1))) x := by
    convert hprod using 1
    · funext y
      simp [gMid, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_hMid {x : ℝ} (hx0 : 0 < x) (hx6 : x < 6) :
    HasDerivAt hMid (kMid x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 4 - y) (-1) x := (hasDerivAt_id x).const_sub (4 : ℝ)
  have hp1 : HasDerivAt (fun y : ℝ => y ^ ((-1 : ℝ) / 3))
      (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hp2 : HasDerivAt (fun y : ℝ => (6 - y) ^ ((-2 : ℝ) / 3))
      (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => 6 - y) (-1) x := (hasDerivAt_id x).const_sub (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((-2 : ℝ) / 3))
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1)) (6 - x) :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith : (6 - x) ≠ 0))
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := (hlin.mul hp1).mul hp2
  have hval : (((-1) * x ^ ((-1 : ℝ) / 3) +
        (4 - x) * (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1))) * (6 - x) ^ ((-2 : ℝ) / 3) +
      (4 - x) * x ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1))) = kMid x := by
    rw [show ((-1 : ℝ) / 3) - 1 = ((-4 : ℝ) / 3) by norm_num,
      show ((-2 : ℝ) / 3) - 1 = ((-5 : ℝ) / 3) by norm_num]
    have hx1 : x ^ ((-1 : ℝ) / 3) = x ^ ((-4 : ℝ) / 3) * x := by
      rw [← Real.rpow_add_one hx0.ne' ((-4 : ℝ) / 3)]
      norm_num
    have hc2 : (6 - x) ^ ((-2 : ℝ) / 3) = (6 - x) ^ ((-5 : ℝ) / 3) * (6 - x) := by
      rw [← Real.rpow_add_one (by linarith : (6 - x) ≠ 0) ((-5 : ℝ) / 3)]
      norm_num
    unfold kMid
    rw [hx1, hc2]
    ring_nf
  have hprod' : HasDerivAt hMid
      ((((-1) * x ^ ((-1 : ℝ) / 3) +
        (4 - x) * (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1))) * (6 - x) ^ ((-2 : ℝ) / 3) +
      (4 - x) * x ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1)))) x := by
    convert hprod using 1
    · funext y
      simp [hMid, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_f6_mid {x : ℝ} (hx0 : 0 < x) (hx6 : x < 6) :
    HasDerivAt f6 (hMid x) x := by
  have hev : f6 =ᶠ[𝓝 x] gMid := by
    filter_upwards [Ioo_mem_nhds hx0 hx6] with y hy
    exact f6_eq_mid (le_of_lt hy.1) (by linarith [hy.2])
  exact (hasDerivAt_gMid hx0 hx6).congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_f6_mid {x : ℝ} (hx0 : 0 < x) (hx6 : x < 6) :
    HasDerivAt (deriv f6) (kMid x) x := by
  have hev : deriv f6 =ᶠ[𝓝 x] hMid := by
    filter_upwards [Ioo_mem_nhds hx0 hx6] with y hy
    exact (hasDerivAt_f6_mid hy.1 hy.2).deriv
  exact (hasDerivAt_hMid hx0 hx6).congr_of_eventuallyEq hev

private lemma deriv2_f6_mid {x : ℝ} (hx0 : 0 < x) (hx6 : x < 6) :
    (deriv^[2] f6) x = kMid x := by
  have h := (hasDerivAt_deriv_f6_mid hx0 hx6).deriv
  simpa [Function.iterate_succ_apply'] using h

private noncomputable def gNeg (x : ℝ) : ℝ :=
  (-x) ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3)

private noncomputable def hNeg (x : ℝ) : ℝ :=
  (x - 4) * (-x) ^ ((-1 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3)

private noncomputable def kNeg (x : ℝ) : ℝ :=
  -8 * (-x) ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3)

private lemma hasDerivAt_gNeg {x : ℝ} (hx : x < 0) :
    HasDerivAt gNeg (hNeg x) x := by
  have hx0 : 0 < -x := neg_pos.mpr hx
  have h1 : HasDerivAt (fun y : ℝ => (-y) ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * (-x) ^ ((2 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
    have houter : HasDerivAt (fun y : ℝ => y ^ ((2 : ℝ) / 3))
        (((2 : ℝ) / 3) * (-x) ^ ((2 : ℝ) / 3 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have h2 : HasDerivAt (fun y : ℝ => (6 - y) ^ ((1 : ℝ) / 3))
      (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => 6 - y) (-1) x := (hasDerivAt_id x).const_sub (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1)) (6 - x) :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith : (6 - x) ≠ 0))
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := h1.mul h2
  have hval : ((((2 : ℝ) / 3) * (-x) ^ ((2 : ℝ) / 3 - 1) * (-1)) *
        (6 - x) ^ ((1 : ℝ) / 3) +
      (-x) ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1))) =
      hNeg x := by
    rw [show ((2 : ℝ) / 3) - 1 = ((-1 : ℝ) / 3) by norm_num,
      show ((1 : ℝ) / 3) - 1 = ((-2 : ℝ) / 3) by norm_num]
    have hxr : (-x) ^ ((2 : ℝ) / 3) = (-x) ^ ((-1 : ℝ) / 3) * (-x) := by
      rw [← Real.rpow_add_one hx0.ne' ((-1 : ℝ) / 3)]
      norm_num
    have hcr : (6 - x) ^ ((1 : ℝ) / 3) = (6 - x) ^ ((-2 : ℝ) / 3) * (6 - x) := by
      rw [← Real.rpow_add_one (by linarith : (6 - x) ≠ 0) ((-2 : ℝ) / 3)]
      norm_num
    unfold hNeg
    rw [hxr, hcr]
    ring_nf
  have hprod' : HasDerivAt gNeg
      ((((2 : ℝ) / 3) * (-x) ^ ((2 : ℝ) / 3 - 1) * (-1)) * (6 - x) ^ ((1 : ℝ) / 3) +
        (-x) ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3 - 1) * (-1))) x := by
    convert hprod using 1
    · funext y
      simp [gNeg, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_hNeg {x : ℝ} (hx : x < 0) :
    HasDerivAt hNeg (kNeg x) x := by
  have hx0 : 0 < -x := neg_pos.mpr hx
  have hlin : HasDerivAt (fun y : ℝ => y - 4) 1 x := (hasDerivAt_id x).sub_const (4 : ℝ)
  have hp1 : HasDerivAt (fun y : ℝ => (-y) ^ ((-1 : ℝ) / 3))
      (((-1 : ℝ) / 3) * (-x) ^ ((-1 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
    have houter : HasDerivAt (fun y : ℝ => y ^ ((-1 : ℝ) / 3))
        (((-1 : ℝ) / 3) * (-x) ^ ((-1 : ℝ) / 3 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hp2 : HasDerivAt (fun y : ℝ => (6 - y) ^ ((-2 : ℝ) / 3))
      (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => 6 - y) (-1) x := (hasDerivAt_id x).const_sub (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((-2 : ℝ) / 3))
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1)) (6 - x) :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith : (6 - x) ≠ 0))
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := (hlin.mul hp1).mul hp2
  have hval : ((1 * (-x) ^ ((-1 : ℝ) / 3) +
        (x - 4) * (((-1 : ℝ) / 3) * (-x) ^ ((-1 : ℝ) / 3 - 1) * (-1))) *
          (6 - x) ^ ((-2 : ℝ) / 3) +
      (x - 4) * (-x) ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1))) = kNeg x := by
    rw [show ((-1 : ℝ) / 3) - 1 = ((-4 : ℝ) / 3) by norm_num,
      show ((-2 : ℝ) / 3) - 1 = ((-5 : ℝ) / 3) by norm_num]
    have hx1 : (-x) ^ ((-1 : ℝ) / 3) = (-x) ^ ((-4 : ℝ) / 3) * (-x) := by
      rw [← Real.rpow_add_one hx0.ne' ((-4 : ℝ) / 3)]
      norm_num
    have hc2 : (6 - x) ^ ((-2 : ℝ) / 3) = (6 - x) ^ ((-5 : ℝ) / 3) * (6 - x) := by
      rw [← Real.rpow_add_one (by linarith : (6 - x) ≠ 0) ((-5 : ℝ) / 3)]
      norm_num
    unfold kNeg
    rw [hx1, hc2]
    ring_nf
  have hprod' : HasDerivAt hNeg
      ((1 * (-x) ^ ((-1 : ℝ) / 3) +
        (x - 4) * (((-1 : ℝ) / 3) * (-x) ^ ((-1 : ℝ) / 3 - 1) * (-1))) *
          (6 - x) ^ ((-2 : ℝ) / 3) +
      (x - 4) * (-x) ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (6 - x) ^ ((-2 : ℝ) / 3 - 1) * (-1))) x := by
    convert hprod using 1
    · funext y
      simp [hNeg, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_f6_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt f6 (hNeg x) x := by
  have hev : f6 =ᶠ[𝓝 x] gNeg := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact f6_eq_neg hy
  exact (hasDerivAt_gNeg hx).congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_f6_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (deriv f6) (kNeg x) x := by
  have hev : deriv f6 =ᶠ[𝓝 x] hNeg := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (hasDerivAt_f6_neg hy).deriv
  exact (hasDerivAt_hNeg hx).congr_of_eventuallyEq hev

private lemma deriv2_f6_neg {x : ℝ} (hx : x < 0) :
    (deriv^[2] f6) x = kNeg x := by
  have h := (hasDerivAt_deriv_f6_neg hx).deriv
  simpa [Function.iterate_succ_apply'] using h

private noncomputable def gPos (x : ℝ) : ℝ :=
  -(x ^ ((2 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3))

private noncomputable def hPos (x : ℝ) : ℝ :=
  (4 - x) * x ^ ((-1 : ℝ) / 3) * (x - 6) ^ ((-2 : ℝ) / 3)

private noncomputable def kPos (x : ℝ) : ℝ :=
  8 * x ^ ((-4 : ℝ) / 3) * (x - 6) ^ ((-5 : ℝ) / 3)

private lemma hasDerivAt_gPos {x : ℝ} (hx : 6 < x) :
    HasDerivAt gPos (hPos x) x := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < x - 6 := sub_pos.mpr hx
  have h1 : HasDerivAt (fun y : ℝ => y ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2 : HasDerivAt (fun y : ℝ => (y - 6) ^ ((1 : ℝ) / 3))
      (((1 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3 - 1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => y - 6) 1 x := (hasDerivAt_id x).sub_const (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3 - 1)) (x - 6) :=
      Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := (h1.mul h2).neg
  have hval : -((((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) * (x - 6) ^ ((1 : ℝ) / 3) +
      x ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3 - 1))) = hPos x := by
    rw [show ((2 : ℝ) / 3) - 1 = ((-1 : ℝ) / 3) by norm_num,
      show ((1 : ℝ) / 3) - 1 = ((-2 : ℝ) / 3) by norm_num]
    have hxr : x ^ ((2 : ℝ) / 3) = x ^ ((-1 : ℝ) / 3) * x := by
      rw [← Real.rpow_add_one hx0.ne' ((-1 : ℝ) / 3)]
      norm_num
    have hcr : (x - 6) ^ ((1 : ℝ) / 3) = (x - 6) ^ ((-2 : ℝ) / 3) * (x - 6) := by
      rw [← Real.rpow_add_one hp0.ne' ((-2 : ℝ) / 3)]
      norm_num
    unfold hPos
    rw [hxr, hcr]
    ring_nf
  have hprod' : HasDerivAt gPos
      (-((((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3 - 1)) * (x - 6) ^ ((1 : ℝ) / 3) +
        x ^ ((2 : ℝ) / 3) * (((1 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3 - 1)))) x := by
    convert hprod using 1
    · funext y
      simp [gPos, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_hPos {x : ℝ} (hx : 6 < x) :
    HasDerivAt hPos (kPos x) x := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < x - 6 := sub_pos.mpr hx
  have hlin : HasDerivAt (fun y : ℝ => 4 - y) (-1) x := (hasDerivAt_id x).const_sub (4 : ℝ)
  have hp1 : HasDerivAt (fun y : ℝ => y ^ ((-1 : ℝ) / 3))
      (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hp2 : HasDerivAt (fun y : ℝ => (y - 6) ^ ((-2 : ℝ) / 3))
      (((-2 : ℝ) / 3) * (x - 6) ^ ((-2 : ℝ) / 3 - 1)) x := by
    have hinner : HasDerivAt (fun y : ℝ => y - 6) 1 x := (hasDerivAt_id x).sub_const (6 : ℝ)
    have houter : HasDerivAt (fun y : ℝ => y ^ ((-2 : ℝ) / 3))
        (((-2 : ℝ) / 3) * (x - 6) ^ ((-2 : ℝ) / 3 - 1)) (x - 6) :=
      Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
    have h := houter.comp x hinner
    simpa [Function.comp_def] using h
  have hprod := (hlin.mul hp1).mul hp2
  have hval : (((-1) * x ^ ((-1 : ℝ) / 3) +
        (4 - x) * (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1))) * (x - 6) ^ ((-2 : ℝ) / 3) +
      (4 - x) * x ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (x - 6) ^ ((-2 : ℝ) / 3 - 1))) = kPos x := by
    rw [show ((-1 : ℝ) / 3) - 1 = ((-4 : ℝ) / 3) by norm_num,
      show ((-2 : ℝ) / 3) - 1 = ((-5 : ℝ) / 3) by norm_num]
    have hx1 : x ^ ((-1 : ℝ) / 3) = x ^ ((-4 : ℝ) / 3) * x := by
      rw [← Real.rpow_add_one hx0.ne' ((-4 : ℝ) / 3)]
      norm_num
    have hc2 : (x - 6) ^ ((-2 : ℝ) / 3) = (x - 6) ^ ((-5 : ℝ) / 3) * (x - 6) := by
      rw [← Real.rpow_add_one hp0.ne' ((-5 : ℝ) / 3)]
      norm_num
    unfold kPos
    rw [hx1, hc2]
    ring_nf
  have hprod' : HasDerivAt hPos
      ((((-1) * x ^ ((-1 : ℝ) / 3) +
        (4 - x) * (((-1 : ℝ) / 3) * x ^ ((-1 : ℝ) / 3 - 1))) * (x - 6) ^ ((-2 : ℝ) / 3) +
      (4 - x) * x ^ ((-1 : ℝ) / 3) *
        (((-2 : ℝ) / 3) * (x - 6) ^ ((-2 : ℝ) / 3 - 1)))) x := by
    convert hprod using 1
    · funext y
      simp [hPos, Pi.mul_apply]
  rwa [hval] at hprod'

private lemma hasDerivAt_f6_pos {x : ℝ} (hx : 6 < x) :
    HasDerivAt f6 (hPos x) x := by
  have hev : f6 =ᶠ[𝓝 x] gPos := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact f6_eq_gt6 hy
  exact (hasDerivAt_gPos hx).congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_f6_pos {x : ℝ} (hx : 6 < x) :
    HasDerivAt (deriv f6) (kPos x) x := by
  have hev : deriv f6 =ᶠ[𝓝 x] hPos := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_f6_pos hy).deriv
  exact (hasDerivAt_hPos hx).congr_of_eventuallyEq hev

private lemma deriv2_f6_pos {x : ℝ} (hx : 6 < x) :
    (deriv^[2] f6) x = kPos x := by
  have h := (hasDerivAt_deriv_f6_pos hx).deriv
  simpa [Function.iterate_succ_apply'] using h

theorem p6_2 : p6_2_stmt := by
  unfold p6_2_stmt
  refine ⟨?_, ?_, ?_⟩
  · apply strictConvexOn_of_deriv2_pos' (convex_Ioi (6 : ℝ))
    · have h1 : ContinuousOn (fun x : ℝ => x ^ ((2 : ℝ) / 3)) (Set.Ioi (6 : ℝ)) :=
        continuousOn_id.rpow_const (fun x hx =>
          Or.inl (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 6) hx)))
      have h2 : ContinuousOn (fun x : ℝ => (x - 6) ^ ((1 : ℝ) / 3)) (Set.Ioi (6 : ℝ)) :=
        (continuousOn_id.sub continuousOn_const).rpow_const
          (fun x hx => Or.inl (ne_of_gt (sub_pos.mpr hx)))
      have hprod : ContinuousOn
          (fun x : ℝ => x ^ ((2 : ℝ) / 3) * (x - 6) ^ ((1 : ℝ) / 3)) (Set.Ioi (6 : ℝ)) := by
        convert h1.mul h2 using 1
      refine hprod.neg.congr ?_
      intro x hx
      exact f6_eq_gt6 (show 6 < x from hx)
    · intro x hx
      have hx6 : 6 < x := show 6 < x from hx
      rw [deriv2_f6_pos hx6]
      unfold kPos
      have hx0 : 0 < x := by linarith
      have hp0 : 0 < x - 6 := sub_pos.mpr hx6
      have ha : 0 < x ^ ((-4 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
      have hb : 0 < (x - 6) ^ ((-5 : ℝ) / 3) := Real.rpow_pos_of_pos hp0 _
      have hpos : 0 < x ^ ((-4 : ℝ) / 3) * (x - 6) ^ ((-5 : ℝ) / 3) := mul_pos ha hb
      rw [show (8 : ℝ) * x ^ ((-4 : ℝ) / 3) * (x - 6) ^ ((-5 : ℝ) / 3) =
        8 * (x ^ ((-4 : ℝ) / 3) * (x - 6) ^ ((-5 : ℝ) / 3)) by ring]
      exact mul_pos (by norm_num) hpos
  · apply strictConcaveOn_of_deriv2_neg' (convex_Iio (0 : ℝ))
    · have h1 : ContinuousOn (fun x : ℝ => (-x) ^ ((2 : ℝ) / 3)) (Set.Iio (0 : ℝ)) :=
        (continuousOn_id.neg).rpow_const (fun x hx =>
          Or.inl (ne_of_gt (neg_pos.mpr (show x < 0 from hx))))
      have h2 : ContinuousOn (fun x : ℝ => (6 - x) ^ ((1 : ℝ) / 3)) (Set.Iio (0 : ℝ)) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          (fun x hx => Or.inl (by linarith [show x < 0 from hx] : 6 - x ≠ 0))
      have hprod : ContinuousOn
          (fun x : ℝ => (-x) ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3)) (Set.Iio (0 : ℝ)) := by
        convert h1.mul h2 using 1
      refine hprod.congr ?_
      intro x hx
      exact f6_eq_neg (show x < 0 from hx)
    · intro x hx
      have hx0 : x < 0 := show x < 0 from hx
      rw [deriv2_f6_neg hx0]
      unfold kNeg
      have h1 : 0 < (-x) ^ ((-4 : ℝ) / 3) := Real.rpow_pos_of_pos (neg_pos.mpr hx0) _
      have h2 : 0 < (6 - x) ^ ((-5 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 6 - x) _
      have hXY : 0 < (-x) ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3) := mul_pos h1 h2
      rw [show (-8 : ℝ) * (-x) ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3) =
        -8 * ((-x) ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3)) by ring]
      exact mul_neg_of_neg_of_pos (by norm_num) hXY
  · apply strictConcaveOn_of_deriv2_neg' (convex_Ioo (0 : ℝ) 6)
    · have h1 : ContinuousOn (fun x : ℝ => x ^ ((2 : ℝ) / 3)) (Set.Ioo (0 : ℝ) 6) :=
        continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (show (0 : ℝ) < x from hx.1)))
      have h2 : ContinuousOn (fun x : ℝ => (6 - x) ^ ((1 : ℝ) / 3)) (Set.Ioo (0 : ℝ) 6) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          (fun x hx => Or.inl (by linarith [show x < 6 from hx.2] : 6 - x ≠ 0))
      have hprod : ContinuousOn
          (fun x : ℝ => x ^ ((2 : ℝ) / 3) * (6 - x) ^ ((1 : ℝ) / 3))
          (Set.Ioo (0 : ℝ) 6) := by
        convert h1.mul h2 using 1
      refine hprod.congr ?_
      intro x hx
      exact f6_eq_mid (le_of_lt (show (0 : ℝ) < x from hx.1))
        (by linarith [show x < 6 from hx.2])
    · intro x hx
      have hx0 : 0 < x := show (0 : ℝ) < x from hx.1
      have hx6 : x < 6 := show x < 6 from hx.2
      rw [deriv2_f6_mid hx0 hx6]
      unfold kMid
      have h1 : 0 < x ^ ((-4 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
      have h2 : 0 < (6 - x) ^ ((-5 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 6 - x) _
      have hXY : 0 < x ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3) := mul_pos h1 h2
      rw [show (-8 : ℝ) * x ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3) =
        -8 * (x ^ ((-4 : ℝ) / 3) * (6 - x) ^ ((-5 : ℝ) / 3)) by ring]
      exact mul_neg_of_neg_of_pos (by norm_num) hXY

end

end awesome_exams.ma117.midterm.y2024_fall.p6
