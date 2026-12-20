module

public import awesome_exams.ma117.final.y2023_fall.p8.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

open MeasureTheory Set
open scoped Interval

namespace awesome_exams.ma117.final.y2023_fall.p8

public section

private noncomputable def h8 (x : ℝ) : ℝ :=
  1 + 2 * x * Real.arctan x - Real.log (1 + x ^ 2)

private lemma h8_hasDerivAt (x : ℝ) :
    HasDerivAt h8 (2 * Real.arctan x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    have h := (hasDerivAt_id' x).const_mul 2
    convert h using 1
    norm_num
  have harctan : HasDerivAt (fun y : ℝ => Real.arctan y)
      (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x
  have hprod := hlin.mul harctan
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    convert h using 1
    norm_num
  have hp1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have h := hsq.const_add 1
    convert h using 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2))
      ((2 * x) / (1 + x ^ 2)) x := by
    have h := hp1.log (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
    simpa using h
  have hsum := (hprod.add_const 1).sub hlog
  convert hsum using 1
  · funext y
    simp [h8]
    ring
  · field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]
    ring

private lemma h8_continuous : Continuous h8 :=
  continuous_iff_continuousAt.mpr fun x => (h8_hasDerivAt x).continuousAt

private lemma h8_ge_one (x : ℝ) : 1 ≤ h8 x := by
  have h0 : h8 0 = 1 := by simp [h8]
  rcases le_total 0 x with hx | hx
  · have hmono : MonotoneOn h8 (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      · exact h8_continuous.continuousOn
      · exact fun y _ => (h8_hasDerivAt y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(h8_hasDerivAt y).deriv]
        have harc : 0 ≤ Real.arctan y := le_of_lt (Real.arctan_pos.mpr hy)
        linarith
    have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
    linarith
  · have hanti : AntitoneOn h8 (Set.Iic (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ))
      · exact h8_continuous.continuousOn
      · exact fun y _ => (h8_hasDerivAt y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Iic] at hy
        have hy' : y < 0 := hy
        rw [(h8_hasDerivAt y).deriv]
        have harc : Real.arctan y ≤ 0 := by
          have hpos : 0 < Real.arctan (-y) := Real.arctan_pos.mpr (by linarith)
          rw [Real.arctan_neg] at hpos
          linarith
        linarith
    have hle := hanti hx (le_rfl : (0 : ℝ) ≤ 0) hx
    linarith

private lemma h8_pos (x : ℝ) : 0 < h8 x := by
  linarith [h8_ge_one x]

private lemma sqrt_h8_hasDerivAt (x : ℝ) (hh : 0 < h8 x) :
    HasDerivAt (fun y : ℝ => Real.sqrt (h8 y) - 1)
      (Real.arctan x / Real.sqrt (h8 x)) x := by
  have hhne : h8 x ≠ 0 := ne_of_gt hh
  have hsqrt := (Real.hasDerivAt_sqrt hhne).comp x (h8_hasDerivAt x)
  have hsub := hsqrt.sub_const 1
  convert hsub using 1
  · funext y
    simp
  · have hpos : 0 < Real.sqrt (h8 x) := Real.sqrt_pos.mpr hh
    field_simp [hpos.ne']

private lemma f8_continuous : Continuous f8 := by
  have hsqrt : Continuous (fun x : ℝ => Real.sqrt (h8 x)) :=
    Real.continuous_sqrt.comp h8_continuous
  refine Real.continuous_arctan.div hsqrt ?_
  intro x
  exact (Real.sqrt_pos.mpr (h8_pos x)).ne'

private lemma f8_eq (x : ℝ) :
    f8 x * ((∫ t in (0 : ℝ)..x, f8 t) + 1) = Real.arctan x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => Real.sqrt (h8 y) - 1) (f8 t) t := by
    intro t _
    simpa [f8, h8] using sqrt_h8_hasDerivAt t (h8_pos t)
  have hint : IntervalIntegrable f8 volume (0 : ℝ) x :=
    f8_continuous.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hh0 : h8 0 = 1 := by simp [h8]
  have hint_val : (∫ t in (0 : ℝ)..x, f8 t) + 1 = Real.sqrt (h8 x) := by
    rw [hFTC, hh0, Real.sqrt_one]
    ring
  rw [hint_val]
  have hpos : 0 < Real.sqrt (h8 x) := Real.sqrt_pos.mpr (h8_pos x)
  change (Real.arctan x / Real.sqrt (h8 x)) * Real.sqrt (h8 x) = Real.arctan x
  exact div_mul_cancel₀ (Real.arctan x) hpos.ne'

theorem p8 : p8_stmt := by
  refine ⟨f8_continuous, f8_eq, ?_⟩
  intro f hfcont hf_eq
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x) x := by
    intro x
    have hInt : IntervalIntegrable f volume (0 : ℝ) x := hfcont.intervalIntegrable _ _
    have hmeas := hfcont.stronglyMeasurableAtFilter volume (nhds x)
    have h := intervalIntegral.integral_hasDerivAt_right hInt hmeas hfcont.continuousAt
    convert h using 1
  have hF0 : F 0 = 0 := by
    simp [F]
  let K : ℝ → ℝ := fun x => (F x + 1) ^ 2 - h8 x
  have hK_hasDerivAt : ∀ x : ℝ, HasDerivAt K 0 x := by
    intro x
    have hbase : HasDerivAt (fun y : ℝ => F y + 1) (f x) x := by
      have h := (hF_deriv x).add_const 1
      convert h using 1
    have hpow := hbase.pow 2
    have hh8 := h8_hasDerivAt x
    have h := hpow.sub hh8
    convert h using 1
    have hmul : f x * (F x + 1) = Real.arctan x := hf_eq x
    have hpow1 : (2 : ℕ) * (F x + 1) ^ (2 - 1) * f x =
        2 * (f x * (F x + 1)) := by
      norm_num
      ring
    rw [hpow1, hmul]
    ring
  have hK_diff : Differentiable ℝ K := fun x => (hK_hasDerivAt x).differentiableAt
  have hK_zero_deriv : ∀ x : ℝ, deriv K x = 0 := fun x => (hK_hasDerivAt x).deriv
  have hK_val : ∀ x : ℝ, K x = 0 := by
    intro x
    have hconst := is_const_of_deriv_eq_zero hK_diff hK_zero_deriv x 0
    have hK0 : K 0 = 0 := by
      simp [K, F, h8]
    rw [hK0] at hconst
    exact hconst
  have hFsq_eq : ∀ x : ℝ, (F x + 1) ^ 2 = h8 x := by
    intro x
    have h := hK_val x
    dsimp [K] at h
    linarith
  have hF_nonzero : ∀ x : ℝ, F x + 1 ≠ 0 := by
    intro x hx0
    have heq := hf_eq x
    rw [hx0, mul_zero] at heq
    have hxz : x = 0 := Real.arctan_eq_zero_iff.mp heq.symm
    rw [hxz, hF0] at hx0
    norm_num at hx0
  have hGcont : Continuous (fun x : ℝ => F x + 1) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (hF_deriv x).add_const 1
    exact h.continuousAt
  have hGpos : ∀ x : ℝ, 0 < F x + 1 := by
    intro x
    by_contra hnot
    have hneg : F x + 1 < 0 := by
      have hle : F x + 1 ≤ 0 := le_of_not_gt hnot
      exact lt_of_le_of_ne hle (hF_nonzero x)
    rcases lt_trichotomy x 0 with hxlt | hxe | hxgt
    · have hcont : ContinuousOn (fun y : ℝ => F y + 1) (Set.Icc x 0) :=
        hGcont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (F x + 1) (F 0 + 1) := by
        constructor
        · linarith
        · rw [hF0]
          norm_num
      have himg := intermediate_value_Icc (le_of_lt hxlt) hcont hmem
      obtain ⟨c, hcmem, hcval⟩ := himg
      exact hF_nonzero c hcval
    · rw [hxe] at hneg
      rw [hF0] at hneg
      norm_num at hneg
    · have hcont : ContinuousOn (fun y : ℝ => F y + 1) (Set.Icc 0 x) :=
        hGcont.continuousOn
      have hmem : (0 : ℝ) ∈ Set.Icc (F x + 1) (F 0 + 1) := by
        constructor
        · linarith
        · rw [hF0]
          norm_num
      have himg := intermediate_value_Icc' (le_of_lt hxgt) hcont hmem
      obtain ⟨c, hcmem, hcval⟩ := himg
      exact hF_nonzero c hcval
  have hF_eq_sqrt : ∀ x : ℝ, F x = Real.sqrt (h8 x) - 1 := by
    intro x
    have hpos : 0 < F x + 1 := hGpos x
    have hsqrt : Real.sqrt (h8 x) = F x + 1 := by
      rw [← hFsq_eq x, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    linarith
  have hF_fun : F = fun x : ℝ => Real.sqrt (h8 x) - 1 := funext hF_eq_sqrt
  intro x
  have hF_deriv' : HasDerivAt (fun y : ℝ => Real.sqrt (h8 y) - 1) (f x) x := by
    have h := hF_deriv x
    rw [hF_fun] at h
    exact h
  have hsqrt_deriv := sqrt_h8_hasDerivAt x (h8_pos x)
  have hval : f x = Real.arctan x / Real.sqrt (h8 x) :=
    hF_deriv'.unique hsqrt_deriv
  simpa [f8, h8] using hval

end

end awesome_exams.ma117.final.y2023_fall.p8
