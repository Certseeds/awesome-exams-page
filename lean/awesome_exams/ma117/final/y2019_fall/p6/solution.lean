module

public import awesome_exams.ma117.final.y2019_fall.p6.statement
import Mathlib.Tactic.Lemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p6

open MeasureTheory Filter
open scoped Topology Interval

public section

private lemma hasDerivAt_astroidY (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt astroidY
      (-(x ^ (-(1 / 3 : ℝ)) * (1 - x ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ))) x := by
  have hx23lt : x ^ (2 / 3 : ℝ) < 1 := by
    have h := Real.rpow_lt_rpow hx0.le hx1 (by norm_num : (0 : ℝ) < (2 / 3 : ℝ))
    simpa using h
  have hinner : HasDerivAt (fun y : ℝ => y ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hu : HasDerivAt (fun y : ℝ => 1 - y ^ (2 / 3 : ℝ))
      (-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub hinner
    convert h using 1
    ring
  have hout : HasDerivAt
      (fun y : ℝ => (1 - y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ))
      ((-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) * (3 / 2 : ℝ) *
        (1 - x ^ (2 / 3 : ℝ)) ^ ((3 / 2 : ℝ) - 1)) x :=
    hu.rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ (3 / 2 : ℝ)))
  have hloc : (fun y : ℝ => astroidY y) =ᶠ[𝓝 x]
      (fun y : ℝ => (1 - y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy
    have hypos : 0 < y := hy
    simp [astroidY, abs_of_pos hypos]
  have hast := hout.congr_of_eventuallyEq hloc
  have hdeq : (-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) * (3 / 2 : ℝ) *
        (1 - x ^ (2 / 3 : ℝ)) ^ ((3 / 2 : ℝ) - 1) =
      -(x ^ (-(1 / 3 : ℝ)) * (1 - x ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)) := by
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num]
    ring
  rwa [hdeq] at hast

private lemma one_add_deriv_sq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    1 + (deriv astroidY x) ^ 2 = x ^ (-(2 / 3 : ℝ)) := by
  have hx23lt : x ^ (2 / 3 : ℝ) < 1 := by
    have h := Real.rpow_lt_rpow hx0.le hx1 (by norm_num : (0 : ℝ) < (2 / 3 : ℝ))
    simpa using h
  have hderiv : deriv astroidY x =
      -(x ^ (-(1 / 3 : ℝ)) * (1 - x ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (hasDerivAt_astroidY x hx0 hx1).deriv
  have hpowx : (x ^ (-(1 / 3 : ℝ))) ^ 2 = x ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hpowu : ((1 - x ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = 1 - x ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hx23lt.le)]
    norm_num
  have hd2 : (deriv astroidY x) ^ 2 =
      x ^ (-(2 / 3 : ℝ)) * (1 - x ^ (2 / 3 : ℝ)) := by
    rw [hderiv, neg_pow, mul_pow, hpowx, hpowu]
    norm_num
  have hprod : x ^ (-(2 / 3 : ℝ)) * x ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]
    norm_num
  calc 1 + (deriv astroidY x) ^ 2
      = 1 + (x ^ (-(2 / 3 : ℝ)) * (1 - x ^ (2 / 3 : ℝ))) := by rw [hd2]
    _ = 1 + (x ^ (-(2 / 3 : ℝ)) - x ^ (-(2 / 3 : ℝ)) * x ^ (2 / 3 : ℝ)) := by ring
    _ = x ^ (-(2 / 3 : ℝ)) := by rw [hprod]; ring

private lemma sqrt_one_add_deriv_sq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (1 + (deriv astroidY x) ^ 2) = x ^ (-(1 / 3 : ℝ)) := by
  rw [one_add_deriv_sq x hx0 hx1]
  rw [Real.sqrt_eq_iff_eq_sq (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  norm_num

private lemma integrand_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    astroidY x * Real.sqrt (1 + (deriv astroidY x) ^ 2) =
      (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ)) := by
  rw [sqrt_one_add_deriv_sq x hx0 hx1]
  simp [astroidY, abs_of_pos hx0]

private noncomputable abbrev F6 (x : ℝ) : ℝ :=
  -((3 / 5 : ℝ) * (1 - x ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ))

private lemma hasDerivAt_F6 (x : ℝ) (hx0 : 0 < x) (_hx1 : x < 1) :
    HasDerivAt F6
      ((1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ))) x := by
  have hinner : HasDerivAt (fun y : ℝ => y ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hu : HasDerivAt (fun y : ℝ => 1 - y ^ (2 / 3 : ℝ))
      (-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub hinner
    convert h using 1
    ring
  have hout : HasDerivAt
      (fun y : ℝ => (1 - y ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ))
      ((-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) * (5 / 2 : ℝ) *
        (1 - x ^ (2 / 3 : ℝ)) ^ ((5 / 2 : ℝ) - 1)) x :=
    hu.rpow_const (Or.inr (by norm_num : (1 : ℝ) ≤ (5 / 2 : ℝ)))
  have h3 := hout.const_mul (-(3 / 5 : ℝ))
  have h3' : HasDerivAt F6
      ((-(3 / 5 : ℝ)) *
        ((-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) * (5 / 2 : ℝ) *
          (1 - x ^ (2 / 3 : ℝ)) ^ ((5 / 2 : ℝ) - 1))) x := by
    simpa [F6] using h3
  have hdeq : (-(3 / 5 : ℝ)) *
      ((-((2 / 3 : ℝ) * x ^ ((2 / 3 : ℝ) - 1))) * (5 / 2 : ℝ) *
        (1 - x ^ (2 / 3 : ℝ)) ^ ((5 / 2 : ℝ) - 1)) =
      (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ)) := by
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      show (5 / 2 : ℝ) - 1 = (3 / 2 : ℝ) by norm_num]
    ring
  rwa [hdeq] at h3'

private lemma continuous_F6 : Continuous F6 := by
  change Continuous (fun x : ℝ => -((3 / 5 : ℝ) * (1 - x ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ)))
  have h1 : Continuous (fun x : ℝ => x ^ (2 / 3 : ℝ)) :=
    Real.continuous_rpow_const (le_of_lt (by norm_num : (0 : ℝ) < (2 / 3 : ℝ)))
  have h2 : Continuous (fun x : ℝ => 1 - x ^ (2 / 3 : ℝ)) :=
    continuous_const.sub h1
  have h3 : Continuous (fun x : ℝ => (1 - x ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ)) :=
    h2.rpow_const (p := (5 / 2 : ℝ)) (fun x => Or.inr (by norm_num : (0 : ℝ) ≤ (5 / 2 : ℝ)))
  have h4 : Continuous (fun x : ℝ => (3 / 5 : ℝ) * (1 - x ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ)) :=
    continuous_const.mul h3
  exact h4.neg

private lemma strictMono_F6 : StrictMonoOn F6 (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) continuous_F6.continuousOn ?_
  intro x hx
  have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := hx
    rw [interior_Icc] at h
    exact h
  have hx0 : 0 < x := hxI.1
  have hx1 : x < 1 := hxI.2
  have hx23lt : x ^ (2 / 3 : ℝ) < 1 := by
    have h := Real.rpow_lt_rpow hx0.le hx1 (by norm_num : (0 : ℝ) < (2 / 3 : ℝ))
    simpa using h
  rw [(hasDerivAt_F6 x hx0 hx1).deriv]
  have hu_pos : 0 < (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hx23lt) _
  have hxpow : 0 < x ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  exact mul_pos hu_pos hxpow

private lemma monotone_F6 : MonotoneOn F6 (Set.uIcc (0 : ℝ) 1) := by
  have h := strictMono_F6.monotoneOn
  simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h

private lemma intervalIntegrable_p :
    IntervalIntegrable
      (fun x : ℝ => (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ)))
      volume (0 : ℝ) 1 := by
  have hint_deriv : IntervalIntegrable (deriv F6) volume (0 : ℝ) 1 :=
    monotone_F6.intervalIntegrable_deriv
  refine hint_deriv.congr_uIoo ?_
  intro x hx
  have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := hx
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  exact (hasDerivAt_F6 x hxI.1 hxI.2).deriv

private lemma astroidY_neg (x : ℝ) : astroidY (-x) = astroidY x := by
  simp [astroidY]

private lemma integrand_even (x : ℝ) :
    astroidY (-x) * Real.sqrt (1 + (deriv astroidY (-x)) ^ 2) =
      astroidY x * Real.sqrt (1 + (deriv astroidY x) ^ 2) := by
  have hcomp : (fun y : ℝ => astroidY (-y)) = astroidY := funext astroidY_neg
  have hderiv : deriv astroidY x = -deriv astroidY (-x) := by
    have h := deriv_comp_neg astroidY x
    rwa [hcomp] at h
  rw [astroidY_neg, hderiv, neg_sq]

theorem p6 : p6_stmt := by
  constructor
  · intro x hx
    have habs_le : |x| ≤ 1 := abs_le.mpr hx
    have hx23_le : |x| ^ ((2 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg x) habs_le (by norm_num)
    have hbase_nn : 0 ≤ 1 - |x| ^ ((2 : ℝ) / 3) := sub_nonneg.mpr hx23_le
    have hy_nn : 0 ≤ astroidY x := Real.rpow_nonneg hbase_nn _
    rw [abs_of_nonneg hy_nn]
    change |x| ^ ((2 : ℝ) / 3) + ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = 1
    rw [← Real.rpow_mul hbase_nn]
    norm_num
  · let g : ℝ → ℝ := fun x => astroidY x * Real.sqrt (1 + (deriv astroidY x) ^ 2)
    have hcongr : Set.EqOn g
        (fun x : ℝ => (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ)))
        (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      exact integrand_eq x hx.1 hx.2
    have hIcongr : (∫ x in (0 : ℝ)..1, g x) =
        ∫ x in (0 : ℝ)..1,
          (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ)) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1) hcongr
    have hderiv_open : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F6
          ((1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ))) x := by
      intro x hx
      exact hasDerivAt_F6 x hx.1 hx.2
    have hftc :
        (∫ x in (0 : ℝ)..1,
            (1 - x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (-(1 / 3 : ℝ))) =
          F6 1 - F6 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
        continuous_F6.continuousOn hderiv_open intervalIntegrable_p
    have hF6val : F6 1 - F6 0 = 3 / 5 := by
      simp [F6]
    have hIpos : (∫ x in (0 : ℝ)..1, g x) = 3 / 5 := by
      rw [hIcongr, hftc, hF6val]
    have hint_pos : IntervalIntegrable g volume (0 : ℝ) 1 := by
      refine intervalIntegrable_p.congr_uIoo ?_
      intro x hx
      rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact (integrand_eq x hx.1 hx.2).symm
    have hint_neg : IntervalIntegrable g volume (-1 : ℝ) 0 := by
      have h1 : IntervalIntegrable (fun x : ℝ => g (-x)) volume (-1 : ℝ) 0 := by
        have h := (IntervalIntegrable.iff_comp_neg (f := g) (a := (0 : ℝ)) (b := (1 : ℝ))).mp
          hint_pos
        simpa using h.symm
      have heq : (fun x : ℝ => g (-x)) = g := funext integrand_even
      rwa [heq] at h1
    have hIneg : (∫ x in (-1 : ℝ)..(0 : ℝ), g x) = ∫ x in (0 : ℝ)..1, g x := by
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (-1 : ℝ)) (b := (0 : ℝ))
      have heq : (fun x : ℝ => g (-x)) = g := funext integrand_even
      simpa [heq] using hcomp
    have hsplit : (∫ x in (-1 : ℝ)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..1, g x) =
        ∫ x in (-1 : ℝ)..1, g x :=
      intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos
    change 2 * Real.pi * (∫ x in (-1 : ℝ)..1, g x) = 12 * Real.pi / 5
    rw [← hsplit, hIneg, hIpos]
    ring

end

end awesome_exams.ma117.final.y2019_fall.p6
