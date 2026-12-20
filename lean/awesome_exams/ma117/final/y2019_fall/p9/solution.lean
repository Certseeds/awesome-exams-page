module

public import awesome_exams.ma117.final.y2019_fall.p9.statement
import Mathlib.Tactic.Lemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p9

open MeasureTheory Filter
open scoped Topology Interval

public section

private lemma hasDerivAt_antideriv9_1 (x : ℝ) :
    HasDerivAt antideriv9_1 (1 / Real.sqrt (1 + Real.exp x)) x := by
  set s : ℝ := Real.sqrt (1 + Real.exp x) with hs_def
  have h1e_pos : 0 < 1 + Real.exp x := by positivity
  have h1e_gt1 : 1 < 1 + Real.exp x := by
    have := Real.exp_pos x
    linarith
  have hs_gt1 : 1 < s := by
    rw [hs_def]
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h1e_gt1
    simpa using h
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsp1_ne : s + 1 ≠ 0 := by linarith
  have hsm1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hs2 : s ^ 2 = 1 + Real.exp x := by
    rw [hs_def]
    exact Real.sq_sqrt h1e_pos.le
  have hexp : HasDerivAt (fun y : ℝ => 1 + Real.exp y) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_add 1
  have hs_deriv : HasDerivAt (fun y : ℝ => Real.sqrt (1 + Real.exp y))
      (Real.exp x / (2 * s)) x := by
    have h := hexp.sqrt (by positivity : (1 + Real.exp x) ≠ 0)
    simpa [hs_def] using h
  have hnum : HasDerivAt (fun y : ℝ => Real.sqrt (1 + Real.exp y) - 1)
      (Real.exp x / (2 * s)) x := hs_deriv.sub_const 1
  have hden : HasDerivAt (fun y : ℝ => Real.sqrt (1 + Real.exp y) + 1)
      (Real.exp x / (2 * s)) x := hs_deriv.add_const 1
  have hquot := hnum.div hden hsp1_ne
  have hquot' : HasDerivAt
      (fun y : ℝ => (Real.sqrt (1 + Real.exp y) - 1) / (Real.sqrt (1 + Real.exp y) + 1))
      ((Real.exp x / (2 * s) * (s + 1) - (s - 1) * (Real.exp x / (2 * s))) / (s + 1) ^ 2) x := by
    convert hquot using 1
  have hr_pos : 0 < (s - 1) / (s + 1) := by
    apply div_pos <;> linarith
  have hne : (Real.sqrt (1 + Real.exp x) - 1) / (Real.sqrt (1 + Real.exp x) + 1) ≠ 0 := by
    rw [← hs_def]
    exact hr_pos.ne'
  have hlog := hquot'.log hne
  have hdeq : ((Real.exp x / (2 * s) * (s + 1) - (s - 1) * (Real.exp x / (2 * s))) / (s + 1) ^ 2) /
      ((Real.sqrt (1 + Real.exp x) - 1) / (Real.sqrt (1 + Real.exp x) + 1)) =
      1 / Real.sqrt (1 + Real.exp x) := by
    rw [← hs_def]
    field_simp [hs_ne, hsp1_ne, hsm1_ne]
    nlinarith [hs2]
  have hlog' := hlog.congr_deriv hdeq
  convert hlog' using 1
  funext y
  simp [antideriv9_1]


private lemma hasDerivAt_antideriv9_2 (x : ℝ) (hx1 : x ≠ 1) :
    HasDerivAt antideriv9_2 ((3 * x + 6) / ((x - 1) ^ 2 * (x ^ 2 + x + 1))) x := by
  have hw : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hq_pos : 0 < x ^ 2 + x + 1 := by
    have h : (x + 1/2) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hsub_deriv : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    have h := (hasDerivAt_id x).sub_const 1
    simpa using h
  have hlog1' : HasDerivAt (fun y : ℝ => Real.log (y - 1)) ((x - 1)⁻¹) x := by
    have h := (Real.hasDerivAt_log hw).comp x hsub_deriv
    simpa [Function.comp_def] using h
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log |y - 1|) ((x - 1)⁻¹) x := by
    simpa [Real.log_abs] using hlog1'
  have hA : HasDerivAt (fun y : ℝ => -2 * Real.log |y - 1|)
      (-2 * (x - 1)⁻¹) x := by
    have h := hlog1.const_mul (-2 : ℝ)
    simpa [mul_comm] using h
  have hB : HasDerivAt (fun y : ℝ => 3 / (y - 1))
      (-3 / (x - 1) ^ 2) x := by
    have hnum : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 x := hasDerivAt_const x 3
    have h := hnum.div hsub_deriv hw
    convert h using 1
    field_simp [hw]
    ring
  have hq_poly : HasDerivAt (fun y : ℝ => y ^ 2 + y + 1) (2 * x + 1) x := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      have h := hasDerivAt_pow 2 x
      convert h using 1
      ring
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h := (h2.add h1).add_const 1
    convert h using 1
  have hC : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + y + 1))
      ((2 * x + 1) / (x ^ 2 + x + 1)) x := by
    have h := hq_poly.log hq_pos.ne'
    convert h using 1
  have htotal := (hA.sub hB).add hC
  have htotal' : HasDerivAt antideriv9_2
      ((-2 * (x - 1)⁻¹ - (-3 / (x - 1) ^ 2)) + (2 * x + 1) / (x ^ 2 + x + 1)) x := by
    convert htotal using 1
    funext y
    simp [antideriv9_2]
  have hq : 1 + x + x ^ 2 ≠ 0 := by
    have hq_pos' : 0 < 1 + x + x ^ 2 := by nlinarith
    exact hq_pos'.ne'
  convert htotal' using 1
  field_simp [hw, hq]
  ring_nf
  field_simp [hq]
  ring


private noncomputable abbrev F3 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sin x / Real.cos x ^ 2) -
    (1 / 2 : ℝ) * Real.log ((1 + Real.sin x) / Real.cos x)

private lemma hasDerivAt_F3 (x : ℝ) (hxI : x ∈ Set.Ioo (Real.pi / 6) (Real.pi / 3)) :
    HasDerivAt F3 (Real.tan x ^ 2 / Real.cos x) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [hxI.1, hxI.2, hpi])
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hxI.1]) (by linarith [hxI.2, hpi])
  have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
  have hsin_cos : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hs := Real.hasDerivAt_sin x
  have hc := Real.hasDerivAt_cos x
  have hc2 : HasDerivAt (fun y : ℝ => Real.cos y ^ 2)
      (2 * Real.cos x * (-Real.sin x)) x := by
    have h := hc.pow 2
    convert h using 1
    ring
  have hdiv1 := hs.div hc2 (pow_ne_zero 2 hcos_ne)
  have hterm1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (Real.sin y / Real.cos y ^ 2))
      ((1 / 2 : ℝ) *
        ((Real.cos x * Real.cos x ^ 2 - Real.sin x * (2 * Real.cos x * (-Real.sin x))) /
          (Real.cos x ^ 2) ^ 2)) x := hdiv1.const_mul (1 / 2 : ℝ)
  have hnum : HasDerivAt (fun y : ℝ => 1 + Real.sin y) (Real.cos x) x :=
    hs.const_add 1
  have hquot := hnum.div hc hcos_ne
  have hf_ne : (1 + Real.sin x) / Real.cos x ≠ 0 := by
    apply div_ne_zero _ hcos_ne
    linarith
  have hlog := hquot.log hf_ne
  have hterm2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log ((1 + Real.sin y) / Real.cos y))
      ((1 / 2 : ℝ) * (((Real.cos x * Real.cos x - (1 + Real.sin x) * (-Real.sin x)) /
        Real.cos x ^ 2) / ((1 + Real.sin x) / Real.cos x))) x := by
    convert hlog.const_mul (1 / 2 : ℝ) using 1
  have hraw := hterm1.sub hterm2
  have hraw' : HasDerivAt F3
      (((1 / 2 : ℝ) *
          ((Real.cos x * Real.cos x ^ 2 - Real.sin x * (2 * Real.cos x * (-Real.sin x))) /
            (Real.cos x ^ 2) ^ 2)) -
        ((1 / 2 : ℝ) * (((Real.cos x * Real.cos x - (1 + Real.sin x) * (-Real.sin x)) /
          Real.cos x ^ 2) / ((1 + Real.sin x) / Real.cos x)))) x := by
    convert hraw using 1
  convert hraw' using 1
  rw [Real.tan_eq_sin_div_cos]
  have hnum_ne : 1 + Real.sin x ≠ 0 := by linarith
  field_simp [hcos_ne, hnum_ne]
  ring_nf
  nlinarith [hsin_cos]


private lemma continuousOn_F3 :
    ContinuousOn F3 (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change ContinuousOn
    (fun x : ℝ => (1 / 2 : ℝ) * (Real.sin x / Real.cos x ^ 2) -
      (1 / 2 : ℝ) * Real.log ((1 + Real.sin x) / Real.cos x))
    (Set.Icc (Real.pi / 6) (Real.pi / 3))
  have hsin : ContinuousOn (fun x : ℝ => Real.sin x) (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
    Real.continuous_sin.continuousOn
  have hcos : ContinuousOn (fun x : ℝ => Real.cos x) (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
    Real.continuous_cos.continuousOn
  have hcos_ne : ∀ x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3), Real.cos x ≠ 0 := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hx.1, hx.2, hpi]
    exact (Real.cos_pos_of_mem_Ioo hxIoo).ne'
  have hterm1 : ContinuousOn
      (fun x : ℝ => (1 / 2 : ℝ) * (Real.sin x / Real.cos x ^ 2))
      (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
    have h2 : ContinuousOn (fun x : ℝ => Real.cos x ^ 2) (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      hcos.pow 2
    have hdiv : ContinuousOn (fun x : ℝ => Real.sin x / Real.cos x ^ 2)
        (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      hsin.div h2 (fun x hx => pow_ne_zero 2 (hcos_ne x hx))
    exact continuousOn_const.mul hdiv
  have hterm2 : ContinuousOn
      (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((1 + Real.sin x) / Real.cos x))
      (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
    have hnum : ContinuousOn (fun x : ℝ => 1 + Real.sin x)
        (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      continuousOn_const.add hsin
    have hquot : ContinuousOn (fun x : ℝ => (1 + Real.sin x) / Real.cos x)
        (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
      hnum.div hcos hcos_ne
    have hquot_ne : ∀ x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3),
        (1 + Real.sin x) / Real.cos x ≠ 0 := by
      intro x hx
      have hxIoo : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [hx.1, hx.2, hpi]
      have hsin_pos : 0 < Real.sin x := by
        have hxpos : 0 < x := by linarith [hx.1, hpi]
        have hxlt : x < Real.pi := by linarith [hx.2, hpi]
        exact Real.sin_pos_of_pos_of_lt_pi hxpos hxlt
      have hnum_ne : 1 + Real.sin x ≠ 0 := by linarith
      have hcos_ne' : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hxIoo).ne'
      exact div_ne_zero hnum_ne hcos_ne'
    have hlog := hquot.log hquot_ne
    exact continuousOn_const.mul hlog
  exact hterm1.sub hterm2

private lemma continuousOn_integrand3 :
    ContinuousOn (fun x : ℝ => Real.tan x ^ 2 / Real.cos x)
      (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htan : ContinuousOn Real.tan (Set.Icc (Real.pi / 6) (Real.pi / 3)) := by
    refine Real.continuousOn_tan_Ioo.mono ?_
    intro x hx
    constructor <;> linarith [hx.1, hx.2, hpi]
  have hcos : ContinuousOn (fun x : ℝ => Real.cos x) (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
    Real.continuous_cos.continuousOn
  have hcos_ne : ∀ x ∈ Set.Icc (Real.pi / 6) (Real.pi / 3), Real.cos x ≠ 0 := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hx.1, hx.2, hpi]
    exact (Real.cos_pos_of_mem_Ioo hxIoo).ne'
  exact (htan.pow 2).div hcos hcos_ne

private lemma eval_F3_pi_div_three :
    F3 (Real.pi / 3) = Real.sqrt 3 - (1 / 2) * Real.log (2 + Real.sqrt 3) := by
  simp only [F3, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have harg : (1 + Real.sqrt 3 / 2) / (1 / 2 : ℝ) = 2 + Real.sqrt 3 := by
    field_simp
  rw [harg]
  have hfirst : (1 / 2 : ℝ) * (Real.sqrt 3 / 2 / (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 := by
    field_simp
  rw [hfirst]

private lemma eval_F3_pi_div_six :
    F3 (Real.pi / 6) = 1 / 3 - (1 / 4) * Real.log 3 := by
  simp only [F3, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
  have harg : (1 + 1 / 2) / (Real.sqrt 3 / 2) = Real.sqrt 3 := by
    field_simp [hs3ne]
    nlinarith [hs3]
  rw [harg, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hfirst : (1 / 2 : ℝ) * (1 / 2 / (Real.sqrt 3 / 2) ^ 2) = 1 / 3 := by
    field_simp [hs3ne]
    nlinarith [hs3]
  rw [hfirst]
  ring

theorem p9_3 : p9_3_stmt := by
  change (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x ^ 2 / Real.cos x) =
      Real.sqrt 3 - 1 / 3 - (1 / 2) * Real.log (2 + Real.sqrt 3) +
        (1 / 4) * Real.log 3
  have hint3 : IntervalIntegrable (fun x : ℝ => Real.tan x ^ 2 / Real.cos x)
      volume (Real.pi / 6) (Real.pi / 3) :=
    continuousOn_integrand3.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  have hderiv3 : ∀ x ∈ Set.Ioo (Real.pi / 6) (Real.pi / 3),
      HasDerivAt F3 (Real.tan x ^ 2 / Real.cos x) x := by
    intro x hx
    exact hasDerivAt_F3 x hx
  have hftc : (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.tan x ^ 2 / Real.cos x) =
      F3 (Real.pi / 3) - F3 (Real.pi / 6) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos])
      continuousOn_F3 hderiv3 hint3
  rw [hftc, eval_F3_pi_div_three, eval_F3_pi_div_six]
  ring


private noncomputable abbrev G4 (x : ℝ) : ℝ := 1 / Real.sqrt |x - x ^ 2|

private noncomputable abbrev F41 (x : ℝ) : ℝ := 2 * Real.arcsin (Real.sqrt x)

private noncomputable abbrev F42 (x : ℝ) : ℝ := Real.arcosh (2 * x - 1)

private lemma hasDerivAt_F41 (x : ℝ) (hx0 : 1 / 2 < x) (hx1 : x < 1) :
    HasDerivAt F41 (G4 x) x := by
  have hxpos : 0 < x := by linarith
  have hxlt1 : x < 1 := hx1
  have hxne : x ≠ 0 := hxpos.ne'
  have hsqrt_lt : Real.sqrt x < 1 := by
    have h := Real.sqrt_lt_sqrt hxpos.le hxlt1
    simpa using h
  have hsqrt_ne1 : Real.sqrt x ≠ 1 := hsqrt_lt.ne
  have hsqrt_ne_m1 : Real.sqrt x ≠ -1 := by
    have hnon : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hsd : HasDerivAt (fun y : ℝ => Real.sqrt y) (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hxne
  have hasd : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt x) ^ 2)) (Real.sqrt x) :=
    Real.hasDerivAt_arcsin hsqrt_ne_m1 hsqrt_ne1
  have hcomp := hasd.comp x hsd
  have hF : HasDerivAt F41
      (2 * ((1 / Real.sqrt (1 - (Real.sqrt x) ^ 2)) * (1 / (2 * Real.sqrt x)))) x := by
    convert hcomp.const_mul 2 using 1
    funext y
    simp [F41]
  change HasDerivAt F41 (1 / Real.sqrt |x - x ^ 2|) x
  have hargabs : |x - x ^ 2| = x - x ^ 2 := by
    have : 0 < x - x ^ 2 := by nlinarith [hxpos, hx1]
    exact abs_of_pos this
  rw [hargabs]
  convert hF using 1
  have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hxpos.le
  have hsqrt_one_minus : Real.sqrt (1 - (Real.sqrt x) ^ 2) = Real.sqrt (1 - x) := by rw [hsqx]
  have hsqrt_prod : Real.sqrt (x - x ^ 2) = Real.sqrt x * Real.sqrt (1 - x) := by
    have hxle : x ≤ 1 := hx1.le
    have hprod : x - x ^ 2 = x * (1 - x) := by ring
    rw [hprod]
    have hxnn : 0 ≤ x := hxpos.le
    have h1x : 0 ≤ 1 - x := by linarith
    exact Real.sqrt_mul hxnn (1 - x)
  rw [hsqrt_one_minus, hsqrt_prod]
  have h1xpos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.2 (by linarith)
  have hxspos : 0 < Real.sqrt x := hsqrt_pos
  field_simp [h1xpos.ne', hxspos.ne']

private lemma hasDerivAt_F42 (x : ℝ) (hx0 : 1 < x) (_hx1 : x < 3 / 2) :
    HasDerivAt F42 (G4 x) x := by
  have hinner : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
    have h := (hasDerivAt_id x).const_mul 2
    have := h.sub_const 1
    simpa using this
  have hu_gt_one : 2 * x - 1 > 1 := by linarith
  have hcosh := Real.hasDerivAt_arcosh (show (2 * x - 1) ∈ Set.Ioi (1 : ℝ) from hu_gt_one)
  have hcomp := hcosh.comp x hinner
  have hF : HasDerivAt F42 ((Real.sqrt ((2 * x - 1) ^ 2 - 1))⁻¹ * 2) x := by
    convert hcomp using 1
    funext y
    simp [F42]
  change HasDerivAt F42 (1 / Real.sqrt |x - x ^ 2|) x
  have hargabs : |x - x ^ 2| = x ^ 2 - x := by
    have hpos : 0 < x ^ 2 - x := by
      have hfac : x ^ 2 - x = x * (x - 1) := by ring
      rw [hfac]
      exact mul_pos (by linarith : 0 < x) (by linarith : 0 < x - 1)
    rw [abs_of_neg (by linarith : x - x ^ 2 < 0)]
    ring
  rw [hargabs]
  convert hF using 1
  have hsqrt_eq : Real.sqrt ((2 * x - 1) ^ 2 - 1) = 2 * Real.sqrt (x ^ 2 - x) := by
    have hpoly : (2 * x - 1) ^ 2 - 1 = 4 * (x ^ 2 - x) := by ring
    rw [hpoly]
    rw [show (4 : ℝ) * (x ^ 2 - x) = 4 * (x ^ 2 - x) by rfl]
    have h4 : Real.sqrt (4 * (x ^ 2 - x)) = Real.sqrt 4 * Real.sqrt (x ^ 2 - x) := by
      apply Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4) (x ^ 2 - x)
    rw [h4]
    norm_num
  rw [hsqrt_eq]
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 - x) := by
    apply Real.sqrt_pos.2
    have hfac : x ^ 2 - x = x * (x - 1) := by ring
    rw [hfac]
    exact mul_pos (by linarith : 0 < x) (by linarith : 0 < x - 1)
  field_simp [hsqrt_pos.ne']


private lemma continuousOn_F41 : ContinuousOn F41 (Set.Icc (1 / 2 : ℝ) 1) := by
  change ContinuousOn (fun x : ℝ => 2 * Real.arcsin (Real.sqrt x)) (Set.Icc (1 / 2 : ℝ) 1)
  have h1 : Continuous (fun x : ℝ => Real.sqrt x) := Real.continuous_sqrt
  have h2 : Continuous (fun x : ℝ => Real.arcsin (Real.sqrt x)) :=
    Real.continuous_arcsin.comp h1
  exact (continuous_const.mul h2).continuousOn

private lemma continuousOn_F42 : ContinuousOn F42 (Set.Icc (1 : ℝ) (3 / 2)) := by
  change ContinuousOn (fun x : ℝ => Real.arcosh (2 * x - 1)) (Set.Icc (1 : ℝ) (3 / 2))
  have hlin : ContinuousOn (fun x : ℝ => 2 * x - 1) (Set.Icc (1 : ℝ) (3 / 2)) :=
    (by fun_prop : Continuous (fun x : ℝ => 2 * x - 1)).continuousOn
  have hmaps : Set.MapsTo (fun x : ℝ => 2 * x - 1) (Set.Icc (1 : ℝ) (3 / 2)) (Set.Ici (1 : ℝ)) := by
    intro x hx
    change (1 : ℝ) ≤ 2 * x - 1
    linarith [hx.1]
  have hcomp := Real.continuousOn_arcosh.comp hlin hmaps
  simpa [Function.comp_def] using hcomp

private lemma eval_F41_diff : F41 1 - F41 (1 / 2 : ℝ) = Real.pi / 2 := by
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    have hsq1 : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnon1 : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
    have hnon2 : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq1.trans hsq2.symm) with h | h
    · exact h
    · have : Real.sqrt 2 = 0 := by linarith
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [this] at hs2
      norm_num at hs2
  have harc_half : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) = Real.pi / 4 := by
    rw [hsqrt_half]
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    exact Real.arcsin_eq_of_sin_eq hsin (by constructor <;> linarith [Real.pi_pos])
  have harc_one : Real.arcsin 1 = Real.pi / 2 := Real.arcsin_one
  simp only [F41, Real.sqrt_one]
  rw [harc_one, harc_half]
  ring

private lemma eval_F42_diff : F42 (3 / 2 : ℝ) - F42 1 = Real.log (2 + Real.sqrt 3) := by
  have h1 : F42 (3 / 2 : ℝ) = Real.log (2 + Real.sqrt 3) := by
    simp only [F42]
    norm_num
    have hs : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
    simp [Real.arcosh, hs]
  have h0 : F42 (1 : ℝ) = 0 := by
    simp only [F42]
    norm_num
  rw [h1, h0]
  ring

theorem p9_4 : p9_4_stmt := by
  change (∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), G4 x) =
    Real.pi / 2 + Real.log (2 + Real.sqrt 3)
  have hderivL : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt F41 (G4 x) x := by
    intro x hx
    exact hasDerivAt_F41 x hx.1 hx.2
  have hderivR : ∀ x ∈ Set.Ioo (1 : ℝ) (3 / 2), HasDerivAt F42 (G4 x) x := by
    intro x hx
    exact hasDerivAt_F42 x hx.1 hx.2
  have hmonoL : MonotoneOn F41 (Set.uIcc (1 / 2 : ℝ) 1) := by
    have hstrict : StrictMonoOn F41 (Set.Icc (1 / 2 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2 : ℝ) 1) continuousOn_F41 ?_
      intro x hx
      have hxI : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
        have h := hx; rw [interior_Icc] at h; exact h
      rw [(hasDerivAt_F41 x hxI.1 hxI.2).deriv]
      change 0 < 1 / Real.sqrt |x - x ^ 2|
      have habs : |x - x ^ 2| = x - x ^ 2 := abs_of_pos (by nlinarith [hxI.1, hxI.2])
      rw [habs]
      have hpos : 0 < x - x ^ 2 := by nlinarith [hxI.1, hxI.2]
      exact one_div_pos.mpr (Real.sqrt_pos.2 hpos)
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact hstrict.monotoneOn
  have hmonoR : MonotoneOn F42 (Set.uIcc (1 : ℝ) (3 / 2)) := by
    have hstrict : StrictMonoOn F42 (Set.Icc (1 : ℝ) (3 / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) (3 / 2)) continuousOn_F42 ?_
      intro x hx
      have hxI : x ∈ Set.Ioo (1 : ℝ) (3 / 2) := by
        have h := hx; rw [interior_Icc] at h; exact h
      rw [(hasDerivAt_F42 x hxI.1 hxI.2).deriv]
      change 0 < 1 / Real.sqrt |x - x ^ 2|
      have hneg : x - x ^ 2 < 0 := by nlinarith [hxI.1, hxI.2]
      have habs : |x - x ^ 2| = x ^ 2 - x := by
        rw [abs_of_neg hneg]; ring
      rw [habs]
      have hpos : 0 < x ^ 2 - x := by nlinarith [hxI.1, hxI.2]
      exact one_div_pos.mpr (Real.sqrt_pos.2 hpos)
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)]
    exact hstrict.monotoneOn
  have hint_derivL : IntervalIntegrable (deriv F41) volume (1 / 2 : ℝ) 1 :=
    hmonoL.intervalIntegrable_deriv
  have hint_derivR : IntervalIntegrable (deriv F42) volume (1 : ℝ) (3 / 2) :=
    hmonoR.intervalIntegrable_deriv
  have hintL : IntervalIntegrable G4 volume (1 / 2 : ℝ) 1 := by
    refine hint_derivL.congr_uIoo ?_
    intro x hx
    have hxI : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
      have h := hx; rw [Set.uIoo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at h; exact h
    exact (hasDerivAt_F41 x hxI.1 hxI.2).deriv
  have hintR : IntervalIntegrable G4 volume (1 : ℝ) (3 / 2) := by
    refine hint_derivR.congr_uIoo ?_
    intro x hx
    have hxI : x ∈ Set.Ioo (1 : ℝ) (3 / 2) := by
      have h := hx; rw [Set.uIoo_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at h; exact h
    exact (hasDerivAt_F42 x hxI.1 hxI.2).deriv
  have hFTC_L : (∫ x in (1 / 2 : ℝ)..1, G4 x) = F41 1 - F41 (1 / 2 : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      continuousOn_F41 hderivL hintL
  have hFTC_R : (∫ x in (1 : ℝ)..(3 / 2 : ℝ), G4 x) = F42 (3 / 2 : ℝ) - F42 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
      continuousOn_F42 hderivR hintR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hintL hintR
  rw [← hsplit, hFTC_L, hFTC_R, eval_F41_diff, eval_F42_diff]


theorem p9_1 : p9_1_stmt := fun x => hasDerivAt_antideriv9_1 x

theorem p9_2 : p9_2_stmt := fun x hx1 => hasDerivAt_antideriv9_2 x hx1

theorem p9 : p9_stmt := ⟨p9_1, ⟨p9_2, ⟨p9_3, p9_4⟩⟩⟩

end

end awesome_exams.ma117.final.y2019_fall.p9
