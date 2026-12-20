module

public import awesome_exams.ma117.final.y2018_fall.p7.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p7

open Filter
open scoped Topology

public section

private lemma hasDerivAt_realPow43 (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt realPow43 ((4 / 3 : ℝ) * realCbrt x) x := by
  unfold realPow43 realCbrt
  have h4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
  have hpoly := (hasDerivAt_pow 4 x)
  have hpoly' : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    convert hpoly using 1
  have hcomp : HasDerivAt (fun t : ℝ => (t ^ 4) ^ (1 / 3 : ℝ))
      ((4 * x ^ 3) * (1 / 3 : ℝ) * (x ^ 4) ^ ((1 / 3 : ℝ) - 1)) x :=
    hpoly'.rpow_const (Or.inl h4)
  convert hcomp using 1
  have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hpow1 : (x ^ 4) ^ (-(2 / 3 : ℝ)) = (x ^ 2) ^ (-(4 / 3 : ℝ)) := by
    have hx4eq : ((x ^ 2) ^ 2) = x ^ 4 := by ring
    rw [← hx4eq]
    rw [← Real.rpow_two (x ^ 2)]
    rw [← Real.rpow_mul (sq_nonneg x)]
    norm_num
  have hpow2 : (x ^ 2) * (x ^ 2) ^ (-(4 / 3 : ℝ)) = (x ^ 2) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_add hx2pos (1 : ℝ) (-(4 / 3 : ℝ))
    have h1 : (x ^ 2) ^ (1 : ℝ) = x ^ 2 := by rw [Real.rpow_one]
    have hsum : (1 : ℝ) + -(4 / 3 : ℝ) = -(1 / 3 : ℝ) := by norm_num
    rw [hsum, h1] at h
    exact h.symm
  have hx3 : x ^ 3 = x * (x ^ 2) := by ring
  symm
  calc (4 * x ^ 3) * (1 / 3 : ℝ) * (x ^ 4) ^ ((1 / 3 : ℝ) - 1)
      = (4 / 3 : ℝ) * (x ^ 3 * (x ^ 4) ^ (-(2 / 3 : ℝ))) := by
        norm_num
        ring
    _ = (4 / 3 : ℝ) * (x ^ 3 * (x ^ 2) ^ (-(4 / 3 : ℝ))) := by rw [hpow1]
    _ = (4 / 3 : ℝ) * (x * ((x ^ 2) * (x ^ 2) ^ (-(4 / 3 : ℝ)))) := by
        rw [hx3]
        ring
    _ = (4 / 3 : ℝ) * (x * (x ^ 2) ^ (-(1 / 3 : ℝ))) := by rw [hpow2]

private lemma hasDerivAt_sin_inv_sq (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sin (1 / (t ^ 2)))
      (-(2 / x ^ 3) * Real.cos (1 / x ^ 2)) x := by
  have hpoly := (hasDerivAt_pow 2 x)
  have hpoly' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert hpoly using 1
    simp
  have hinv0 := hpoly'.inv (pow_ne_zero 2 hx)
  have hinv_fun : ((fun t : ℝ => t ^ 2)⁻¹) = fun t : ℝ => 1 / (t ^ 2) := by
    funext t
    rw [Pi.inv_apply, one_div]
  have hinv_val : -(2 * x) / (x ^ 2) ^ 2 = -(2 / x ^ 3) := by
    field_simp [hx]
  rw [hinv_fun, hinv_val] at hinv0
  have hsin0 := (Real.hasDerivAt_sin (1 / x ^ 2)).comp x hinv0
  have hsin_fun : (Real.sin ∘ fun t : ℝ => 1 / (t ^ 2)) =
      fun t : ℝ => Real.sin (1 / (t ^ 2)) := by
    funext t
    rfl
  rw [hsin_fun] at hsin0
  convert hsin0 using 1
  ring

private lemma realPow43_abs_eq (x : ℝ) :
    |realPow43 x| = |x| ^ (4 / 3 : ℝ) := by
  unfold realPow43
  have hx4nonneg : 0 ≤ x ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  have hnonneg : 0 ≤ (x ^ 4) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx4nonneg _
  rw [abs_of_nonneg hnonneg]
  have hx4 : x ^ 4 = |x| ^ 4 := by
    rw [← abs_pow x 4, abs_of_nonneg hx4nonneg]
  rw [hx4]
  rw [← Real.rpow_ofNat |x| 4]
  rw [← Real.rpow_mul (abs_nonneg x)]
  norm_num

private lemma hasDerivAt_h_ne (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt h
      ((4 / 3 : ℝ) * realCbrt x * Real.sin (1 / (x ^ 2)) -
        2 * realPow43 x * Real.cos (1 / (x ^ 2)) / x ^ 3) x := by
  have hpow := hasDerivAt_realPow43 x hx
  have hsin := hasDerivAt_sin_inv_sq x hx
  have hprod0 := hpow.mul hsin
  have hprod_fun : (realPow43 * fun t : ℝ => Real.sin (1 / (t ^ 2))) =
      fun t : ℝ => realPow43 t * Real.sin (1 / (t ^ 2)) := by
    funext t
    simp [Pi.mul_apply]
  rw [hprod_fun] at hprod0
  have hev : h =ᶠ[𝓝 x] (fun t : ℝ => realPow43 t * Real.sin (1 / (t ^ 2))) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    unfold h
    simp [ht]
  have hderiv := hprod0.congr_of_eventuallyEq hev
  convert hderiv using 1
  field_simp [hx]
  ring

private lemma hasDerivAt_h_zero : HasDerivAt h 0 0 := by
  have hfun : (fun t : ℝ => t⁻¹ • (h (0 + t) - h 0)) =
      fun t : ℝ => t⁻¹ * (realPow43 t * Real.sin (1 / (t ^ 2))) := by
    funext t
    rw [zero_add]
    by_cases ht : t = 0
    · subst t
      simp [h]
    · simp [h, ht, smul_eq_mul]
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖t⁻¹ * (realPow43 t * Real.sin (1 / (t ^ 2)))‖ ≤ |t| ^ (1 / 3 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    have hsin_le : |Real.sin (1 / (t ^ 2))| ≤ 1 := Real.abs_sin_le_one _
    have habs_pow : |realPow43 t| = |t| ^ (4 / 3 : ℝ) := realPow43_abs_eq t
    have hapos : 0 < |t| := abs_pos.mpr htne
    have hratio : |realPow43 t| / |t| = |t| ^ (1 / 3 : ℝ) := by
      rw [habs_pow, show (1 / 3 : ℝ) = (4 / 3 : ℝ) - 1 by norm_num]
      rw [Real.rpow_sub hapos (4 / 3 : ℝ) 1, Real.rpow_one]
    calc ‖t⁻¹ * (realPow43 t * Real.sin (1 / (t ^ 2)))‖
        = ‖t⁻¹‖ * ‖realPow43 t * Real.sin (1 / (t ^ 2))‖ := norm_mul _ _
      _ = |t⁻¹| * (|realPow43 t| * |Real.sin (1 / (t ^ 2))|) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ = |t|⁻¹ * (|realPow43 t| * |Real.sin (1 / (t ^ 2))|) := by rw [abs_inv]
      _ ≤ |t|⁻¹ * (|realPow43 t| * 1) := by
          have h1 : 0 ≤ |t|⁻¹ := inv_nonneg.mpr (abs_nonneg t)
          have h2 : 0 ≤ |realPow43 t| := abs_nonneg _
          have hmul : |realPow43 t| * |Real.sin (1 / (t ^ 2))| ≤ |realPow43 t| * 1 :=
            mul_le_mul_of_nonneg_left hsin_le h2
          exact mul_le_mul_of_nonneg_left hmul h1
      _ = |realPow43 t| / |t| := by
          rw [div_eq_mul_inv]
          ring
      _ = |t| ^ (1 / 3 : ℝ) := hratio
  have ha_tend : Tendsto (fun t : ℝ => |t| ^ (1 / 3 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous fun t : ℝ => |t| ^ (1 / 3 : ℝ) :=
      (Real.continuous_rpow_const (q := (1 / 3 : ℝ)) (by norm_num)).comp continuous_abs
    have h : Tendsto (fun t : ℝ => |t| ^ (1 / 3 : ℝ)) (𝓝[≠] (0 : ℝ))
        (𝓝 (|(0 : ℝ)| ^ (1 / 3 : ℝ))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hshift_tend : Tendsto
      (fun t : ℝ => t⁻¹ * (realPow43 t * Real.sin (1 / (t ^ 2))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm' hbound ha_tend
  have hgoal : Tendsto (fun t : ℝ => t⁻¹ • (h (0 + t) - h 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    Tendsto.congr' (EventuallyEq.of_eq hfun.symm) hshift_tend
  exact hasDerivAt_iff_tendsto_slope_zero.mpr hgoal

theorem p7_1 : p7_1_stmt := by
  constructor
  · exact hasDerivAt_h_zero
  · intro x hx
    exact hasDerivAt_h_ne x hx

private noncomputable def xs (n : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹

private lemma xs_eq (n : ℕ) :
    xs n = (2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  unfold xs
  have ha : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_neg ha (1 / 2 : ℝ)).symm

private lemma realPow43_ratio_neg_half (A : ℝ) (hA : 0 < A) :
    realPow43 (A ^ (-(1 / 2 : ℝ))) / (A ^ (-(1 / 2 : ℝ))) ^ 3 = A ^ (5 / 6 : ℝ) := by
  unfold realPow43
  have hx4 : (A ^ (-(1 / 2 : ℝ))) ^ 4 = A ^ (-(2 : ℝ)) := by
    rw [show (A ^ (-(1 / 2 : ℝ))) ^ 4 = (A ^ (-(1 / 2 : ℝ))) ^ (4 : ℝ) by
      rw [Real.rpow_ofNat]]
    rw [← Real.rpow_mul hA.le (-(1 / 2 : ℝ)) 4]
    norm_num
  have hpow43 : ((A ^ (-(1 / 2 : ℝ))) ^ 4) ^ (1 / 3 : ℝ) = A ^ (-(2 / 3 : ℝ)) := by
    rw [hx4]
    rw [← Real.rpow_mul hA.le (-(2 : ℝ)) (1 / 3 : ℝ)]
    norm_num
  have hx3 : (A ^ (-(1 / 2 : ℝ))) ^ 3 = A ^ (-(3 / 2 : ℝ)) := by
    rw [show (A ^ (-(1 / 2 : ℝ))) ^ 3 = (A ^ (-(1 / 2 : ℝ))) ^ (3 : ℝ) by
      rw [Real.rpow_ofNat]]
    rw [← Real.rpow_mul hA.le (-(1 / 2 : ℝ)) 3]
    norm_num
  rw [hpow43, hx3]
  rw [← Real.rpow_sub hA (-(2 / 3 : ℝ)) (-(3 / 2 : ℝ))]
  norm_num

private lemma deriv_h_xs (n : ℕ) (hn : 1 ≤ n) :
    deriv h (xs n) = -2 * (2 * Real.pi * (n : ℝ)) ^ (5 / 6 : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hApos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  have hxne : xs n ≠ 0 := by
    rw [xs_eq n]
    exact (Real.rpow_pos_of_pos hApos _).ne'
  have hderiv := (p7_1.2 (xs n) hxne).deriv
  have hinv_sq : 1 / (xs n) ^ 2 = 2 * Real.pi * (n : ℝ) := by
    rw [xs_eq n]
    have hxsq : ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 2 =
        (2 * Real.pi * (n : ℝ))⁻¹ := by
      rw [show ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 2 =
          ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) by
        rw [Real.rpow_ofNat]]
      rw [← Real.rpow_mul hApos.le (-(1 / 2 : ℝ)) 2]
      have : -(1 / 2 : ℝ) * 2 = -(1 : ℝ) := by norm_num
      rw [this, Real.rpow_neg_one]
    rw [hxsq, one_div, inv_inv]
  have hsin0 : Real.sin (1 / (xs n) ^ 2) = 0 := by
    rw [hinv_sq]
    rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    rw [show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hcos0 : Real.cos (1 / (xs n) ^ 2) = 1 := by
    rw [hinv_sq]
    rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    rw [Real.cos_nat_mul_two_pi]
  have hsimple : deriv h (xs n) = -2 * realPow43 (xs n) / (xs n) ^ 3 := by
    rw [hderiv, hsin0, hcos0]
    ring
  rw [hsimple, xs_eq n]
  have hratio := realPow43_ratio_neg_half (2 * Real.pi * (n : ℝ)) hApos
  rw [show -2 * realPow43 ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) /
        ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 3 =
        -2 * (realPow43 ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) /
          ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 3) by ring]
  rw [hratio]

theorem p7_2 : p7_2_stmt := by
  intro hcont
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    hnat.atTop_mul_const (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hA_tend : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop := by
    refine Tendsto.congr (fun n => ?_) hmul
    ring
  have hxs_tend : Tendsto xs atTop (𝓝 (0 : ℝ)) := by
    have hcomp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))).comp hA_tend
    refine Tendsto.congr (fun n => ?_) hcomp
    exact (xs_eq n).symm
  have hpow_tend : Tendsto (fun n : ℕ => (2 * Real.pi * (n : ℝ)) ^ (5 / 6 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (5 / 6 : ℝ))).comp hA_tend
  have hev_large : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < (2 * Real.pi * (n : ℝ)) ^ (5 / 6 : ℝ) :=
    hpow_tend.eventually (eventually_gt_atTop (1 / 2 : ℝ))
  have hev_deriv_lt : ∀ᶠ n in atTop, deriv h (xs n) < -1 := by
    filter_upwards [hev_large, eventually_ge_atTop (1 : ℕ)] with n hn h1
    rw [deriv_h_xs n h1]
    linarith
  have hcont0 : Tendsto (deriv h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have ht := hcont.tendsto
    simpa [p7_1.1.deriv] using ht
  have hcomp_tend : Tendsto (fun n : ℕ => deriv h (xs n)) atTop (𝓝 (0 : ℝ)) :=
    hcont0.comp hxs_tend
  rcases Metric.tendsto_atTop.mp hcomp_tend (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
  rw [Filter.eventually_atTop] at hev_deriv_lt
  rcases hev_deriv_lt with ⟨N0, hN0⟩
  let n := max N N0
  have hnear := hN n (le_max_left _ _)
  have hlt := hN0 n (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at hnear
  have hgt : -(1 / 2 : ℝ) < deriv h (xs n) := (abs_lt.mp hnear).1
  linarith

theorem p7 : p7_stmt := ⟨p7_1, p7_2⟩

end

end awesome_exams.ma117.final.y2018_fall.p7
