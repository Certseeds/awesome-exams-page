module

public import awesome_exams.ma117.final.y2022_fall.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p7

open MeasureTheory Filter
open scoped Topology

public section

theorem p7_1 : p7_1_stmt := by
  intro x hcos
  unfold antideriv7_1 integrand7_1
  have h1 : HasDerivAt (fun t : ℝ => t * Real.tan t)
      (Real.tan x + x * (1 / Real.cos x ^ 2)) x := by
    have htan := Real.hasDerivAt_tan hcos
    have hid := hasDerivAt_id x
    have h := hid.mul htan
    convert h using 1
    · ext t; simp
    · simp
  have h2 : HasDerivAt (fun t : ℝ => Real.log |Real.cos t|)
      ((-Real.sin x) / Real.cos x) x := by
    have hc := (Real.hasDerivAt_cos x).log hcos
    simpa only [Real.log_abs] using hc
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    have h := (hasDerivAt_pow 2 x).div_const 2
    convert h using 1
    norm_num
  have hsum := (h1.add h2).sub h3
  convert hsum using 1
  rw [Real.tan_eq_sin_div_cos]
  have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  field_simp [hcos]
  rw [hsin]
  ring

private noncomputable def F72 (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.exp (-2 * x) * Real.arctan (Real.exp x) -
    (1 / 2 : ℝ) * Real.exp (-x) +
    (1 / 2 : ℝ) * Real.arctan (Real.exp (-x))

private lemma hasDerivAt_F72 (x : ℝ) :
    HasDerivAt F72 (integrand7_2 x) x := by
  have hexp_neg2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t))
      (Real.exp (-2 * x) * (-2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) x := by
      simpa using HasDerivAt.const_mul (-2 : ℝ) (hasDerivAt_id x)
    exact hlin.exp
  have hatan_pos : HasDerivAt (fun t : ℝ => Real.arctan (Real.exp t))
      ((1 + (Real.exp x) ^ 2)⁻¹ * Real.exp x) x := by
    have h := (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
    simpa [Function.comp_def] using h
  have hterm1 : HasDerivAt
      (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-2 * t) * Real.arctan (Real.exp t))
      ((-(1 / 2 : ℝ) * (Real.exp (-2 * x) * (-2))) * Real.arctan (Real.exp x) +
        (-(1 / 2 : ℝ) * Real.exp (-2 * x)) * ((1 + (Real.exp x) ^ 2)⁻¹ * Real.exp x)) x :=
    (hexp_neg2.const_mul (-(1 / 2 : ℝ))).mul hatan_pos
  have hexp_neg1 : HasDerivAt (fun t : ℝ => Real.exp (-t))
      (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id x).neg.exp
  have hterm2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-t))
      ((1 / 2 : ℝ) * (Real.exp (-x) * (-1))) x :=
    hexp_neg1.const_mul (1 / 2 : ℝ)
  have hatan_neg : HasDerivAt (fun t : ℝ => Real.arctan (Real.exp (-t)))
      ((1 + (Real.exp (-x)) ^ 2)⁻¹ * (Real.exp (-x) * (-1))) x := by
    have h := (Real.hasDerivAt_arctan (Real.exp (-x))).comp x hexp_neg1
    simpa [Function.comp_def] using h
  have hterm3 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.arctan (Real.exp (-t)))
      ((1 / 2 : ℝ) * ((1 + (Real.exp (-x)) ^ 2)⁻¹ * (Real.exp (-x) * (-1)))) x :=
    hatan_neg.const_mul (1 / 2 : ℝ)
  have hsum := (hterm1.sub hterm2).add hterm3
  have hF : F72 = fun t : ℝ =>
      -(1 / 2 : ℝ) * Real.exp (-2 * t) * Real.arctan (Real.exp t) -
        (1 / 2 : ℝ) * Real.exp (-t) +
        (1 / 2 : ℝ) * Real.arctan (Real.exp (-t)) := rfl
  rw [hF]
  convert hsum using 1
  unfold integrand7_2
  have hexp_pos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have h2 : Real.exp (2 * x) = (Real.exp x) ^ 2 := by
    rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add, sq]
  have h3 : Real.exp (-2 * x) = ((Real.exp x) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg, h2]
  rw [h1, h2, h3]
  have hden1 : 1 + (Real.exp x) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + ((Real.exp x)⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hexp_pos, hden1, hden2]
  ring

private lemma F72_zero : F72 0 = -(1 / 2 : ℝ) := by
  unfold F72
  simp
  ring

private lemma tendsto_F72_atTop : Tendsto F72 atTop (𝓝 0) := by
  have hneg1 : Tendsto (fun x : ℝ => -x) atTop atBot :=
    tendsto_neg_atTop_atBot
  have hexp1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hneg1
  have hneg2 : Tendsto (fun x : ℝ => -2 * x) atTop atBot := by
    have h := (tendsto_const_mul_atBot_iff_neg (l := atTop)
      (f := fun x : ℝ => x) (r := (-2 : ℝ)) tendsto_id).mpr (by norm_num)
    simpa using h
  have hexp2 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hneg2
  have ht1 : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * Real.exp (-2 * x) * Real.arctan (Real.exp x))
      atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ,
        ‖-(1 / 2 : ℝ) * Real.exp (-2 * x) * Real.arctan (Real.exp x)‖ ≤
          (Real.pi / 4) * Real.exp (-2 * x) := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
      have harctan : |Real.arctan (Real.exp x)| ≤ Real.pi / 2 := by
        have h := Real.arctan_mem_Ioo (Real.exp x)
        exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      calc (1 / 2 : ℝ) * Real.exp (-2 * x) * |Real.arctan (Real.exp x)|
          ≤ (1 / 2 : ℝ) * Real.exp (-2 * x) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left harctan (by positivity)
        _ = (Real.pi / 4) * Real.exp (-2 * x) := by ring
    have hupper : Tendsto (fun x : ℝ => (Real.pi / 4) * Real.exp (-2 * x)) atTop (𝓝 0) := by
      simpa using hexp2.const_mul (Real.pi / 4)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
        (Eventually.of_forall hbound) hupper)
  have ht2 : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using hexp1.const_mul (1 / 2 : ℝ)
  have ht3 : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.arctan (Real.exp (-x))) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => Real.arctan (Real.exp (-x))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.arctan_zero] using
        (Real.continuous_arctan.continuousAt (x := (0 : ℝ))).tendsto.comp hexp1
    simpa using ha.const_mul (1 / 2 : ℝ)
  have hF : F72 = fun x : ℝ =>
      -(1 / 2 : ℝ) * Real.exp (-2 * x) * Real.arctan (Real.exp x) -
        (1 / 2 : ℝ) * Real.exp (-x) +
        (1 / 2 : ℝ) * Real.arctan (Real.exp (-x)) := rfl
  rw [hF]
  simpa using (ht1.sub ht2).add ht3

private lemma integrableOn_integrand72 :
    IntegrableOn integrand7_2 (Set.Ioi (0 : ℝ)) := by
  have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi (0 : ℝ)) :=
    exp_neg_integrableOn_Ioi (0 : ℝ) (b := 2) (by norm_num)
  have hupper : IntegrableOn (fun x : ℝ => (Real.pi / 2) * Real.exp (-2 * x))
      (Set.Ioi (0 : ℝ)) := by
    have h : Integrable (fun x : ℝ => Real.exp (-2 * x)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hexp_int
    exact h.const_mul (Real.pi / 2)
  have hcont : Continuous integrand7_2 := by
    unfold integrand7_2
    refine (Real.continuous_arctan.comp Real.continuous_exp).div ?_ ?_
    · fun_prop
    · intro x
      exact (Real.exp_pos (2 * x)).ne'
  have hmeas : AEStronglyMeasurable integrand7_2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖integrand7_2 x‖ ≤ (Real.pi / 2) * Real.exp (-2 * x) := by
    filter_upwards with x
    unfold integrand7_2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv,
      ← Real.exp_neg, show -(2 * x) = -2 * x by ring]
    have harctan : |Real.arctan (Real.exp x)| ≤ Real.pi / 2 := by
      have h := Real.arctan_mem_Ioo (Real.exp x)
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    exact mul_le_mul_of_nonneg_right harctan (Real.exp_pos _).le
  exact Integrable.mono' hupper hmeas hbound

theorem p7_2 : p7_2_stmt := by
  unfold p7_2_stmt
  have hint := integrableOn_integrand72
  refine ⟨hint, ?_⟩
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (a := (0 : ℝ)) (f := F72) (f' := integrand7_2)
    (hasDerivAt_F72 0).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_F72 x)
    hint tendsto_F72_atTop
  rw [hval, F72_zero]
  norm_num

private lemma hasDerivAt_F73 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log t - (1 / 2 : ℝ) * Real.log (1 + t ^ 2) +
        (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹)
      (1 / (x * (1 + x ^ 2) ^ 2)) x := by
  have hu : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    have h := (hasDerivAt_pow 2 x).const_add 1
    simpa [add_comm] using h
  have hu0 : 1 + x ^ 2 ≠ 0 := by positivity
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log t) (1 / x) x := by
    have h := Real.hasDerivAt_log hx.ne'
    simpa [one_div] using h
  have hlogu : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2))
      ((2 * x) / (1 + x ^ 2)) x := hu.log hu0
  have hinv : HasDerivAt (fun t : ℝ => (1 + t ^ 2)⁻¹)
      (-(2 * x) / (1 + x ^ 2) ^ 2) x := hu.inv hu0
  have hlast := HasDerivAt.const_mul (1 / 2 : ℝ) hinv
  have hhalf := HasDerivAt.const_mul (1 / 2 : ℝ) hlogu
  have hsum := (hlog1.sub hhalf).add hlast
  convert hsum using 1
  field_simp [hx.ne', hu0]
  ring

private lemma integral_FTC_p7 {a b : ℝ} {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable)

private lemma uIcc_one_sqrt3_le {x : ℝ}
    (hx : x ∈ Set.uIcc (1 : ℝ) (Real.sqrt 3)) : 1 ≤ x := by
  have h1le : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.one_le_sqrt]
    norm_num
  rw [Set.uIcc_of_le h1le] at hx
  exact hx.1

theorem p7_3 : p7_3_stmt := by
  unfold p7_3_stmt
  let F : ℝ → ℝ := fun t => Real.log t - (1 / 2 : ℝ) * Real.log (1 + t ^ 2) +
        (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹
  have hmul : (∫ x in (1 : ℝ)..(Real.sqrt 3), integrand7_3 x) =
      ∫ x in (1 : ℝ)..(Real.sqrt 3), 1 / (x * (1 + x ^ 2) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    unfold integrand7_3
    ring
  rw [hmul]
  have hF' : ∀ x ∈ Set.uIcc (1 : ℝ) (Real.sqrt 3),
      HasDerivAt F (1 / (x * (1 + x ^ 2) ^ 2)) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [uIcc_one_sqrt3_le hx]
    dsimp only [F]
    exact hasDerivAt_F73 hxpos
  have hint : ∫ x in (1 : ℝ)..(Real.sqrt 3), 1 / (x * (1 + x ^ 2) ^ 2) = F (Real.sqrt 3) - F 1 := by
    apply integral_FTC_p7 hF'
    rw [show Set.uIcc (1 : ℝ) (Real.sqrt 3) = Set.Icc (1 : ℝ) (Real.sqrt 3) from
      Set.uIcc_of_le (by rw [Real.one_le_sqrt]; norm_num)]
    apply ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).pow 2)).continuousOn
    · intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      positivity
  rw [hint]
  unfold F
  have hsqrt3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlogsqrt : Real.log (Real.sqrt 3) = Real.log 3 / 2 :=
    Real.log_sqrt (by norm_num)
  have hlog4 : Real.log (1 + Real.sqrt 3 ^ 2) = 2 * Real.log 2 := by
    rw [hsqrt3]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2' : Real.log (1 + (1 : ℝ) ^ 2) = Real.log 2 := by norm_num
  rw [hlogsqrt, hlog4, hlog2']
  simp only [one_pow, Real.log_one]
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  field_simp
  ring

theorem p7_4 : p7_4_stmt := by
  intro x hx hx2
  unfold antideriv7_4 integrand7_4
  have hu0 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hu_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert h using 1
    norm_num
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (-x / Real.sqrt (1 - x ^ 2)) x := by
    have h0 : (1 - x ^ 2) ≠ 0 := hu0
    have hs := (Real.hasDerivAt_sqrt h0).comp x hu
    convert hs using 1
    · funext t; rfl
    · have hs0 : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      field_simp [hs0]
  have hA : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2) / t)
      (-1 / (x ^ 2 * Real.sqrt (1 - x ^ 2))) x := by
    have hs := hsqrt.div (hasDerivAt_id x) hx
    convert hs using 1
    · ext t; simp [div_eq_mul_inv]
    · simp only [id]
      have hs0 : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
      field_simp [hx, hs0]
      rw [hsq]
      ring
  have hlogu : HasDerivAt (fun t : ℝ => Real.log (1 - t ^ 2))
      ((-2 * x) / (1 - x ^ 2)) x := hu.log hu0
  have hprod : HasDerivAt (fun t : ℝ => (-(Real.sqrt (1 - t ^ 2) / t)) *
      Real.log (1 - t ^ 2))
      ((1 / (x ^ 2 * Real.sqrt (1 - x ^ 2))) * Real.log (1 - x ^ 2) +
        (-(Real.sqrt (1 - x ^ 2) / x)) * ((-2 * x) / (1 - x ^ 2))) x := by
    have hnegA : HasDerivAt (fun t : ℝ => -(Real.sqrt (1 - t ^ 2) / t))
        (1 / (x ^ 2 * Real.sqrt (1 - x ^ 2))) x := by
      have h := hA.neg
      convert h using 1
      ring
    have h := hnegA.mul hlogu
    exact h
  have harcsin : HasDerivAt (fun t : ℝ => -2 * Real.arcsin t)
      (-2 * (1 / Real.sqrt (1 - x ^ 2))) x := by
    have hx1 : x ≠ -1 := by intro h; rw [h] at hx2; norm_num at hx2
    have hx2' : x ≠ 1 := by intro h; rw [h] at hx2; norm_num at hx2
    exact HasDerivAt.const_mul (-2 : ℝ) (Real.hasDerivAt_arcsin hx1 hx2')
  have hsum := hprod.add harcsin
  convert hsum using 1
  · ext t
    simp only [Pi.add_apply]
    ring
  · have hs0 : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt hu_pos)
    field_simp [hx, hu0, hs0]
    rw [hs2]
    ring

theorem p7 : p7_stmt := ⟨p7_1, p7_2, p7_3, p7_4⟩

end

end awesome_exams.ma117.final.y2022_fall.p7
