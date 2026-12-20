module

public import awesome_exams.ma117.final.y2021_fall.p9.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p9

open Filter MeasureTheory
open scoped Topology

public section

private lemma deriv_log_cube (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun z : ℝ => Real.log z ^ 3 / 3) (integrand9_1 x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have h := (hlog.pow 3).div_const 3
  convert h using 1
  unfold integrand9_1
  field_simp [hx]
  ring

theorem p9_1 : p9_1_stmt := by
  unfold p9_1_stmt
  have hcont : ContinuousOn integrand9_1
      (Set.uIcc (Real.exp (-1)) (Real.exp 1)) := by
    intro x hx
    rw [Set.uIcc_of_le (Real.exp_le_exp.mpr (by norm_num))] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos (-1)) hx.1
    exact (((Real.continuousAt_log hxpos.ne').pow 2).div
      continuousAt_id hxpos.ne').continuousWithinAt
  have hderiv : ∀ x ∈ Set.uIcc (Real.exp (-1)) (Real.exp 1),
      HasDerivAt (fun z : ℝ => Real.log z ^ 3 / 3) (integrand9_1 x) x := by
    intro x hx
    rw [Set.uIcc_of_le (Real.exp_le_exp.mpr (by norm_num))] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos (-1)) hx.1
    exact deriv_log_cube x hxpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [Real.log_exp]
  norm_num

private noncomputable def F9_2 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan (Real.sqrt (x ^ 2 - 1)) + Real.sqrt (x ^ 2 - 1) / (2 * x ^ 2)

private lemma F9_2_deriv (x : ℝ) (hx : 1 < x) :
    HasDerivAt F9_2 (integrand9_2 x) x := by
  have hxpos : 0 < x := by linarith
  have hx0 : x ≠ 0 := hxpos.ne'
  have hx2pos : 0 < x ^ 2 - 1 := by
    have hmul : 0 < (x - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
    nlinarith [hmul]
  have hs0 : Real.sqrt (x ^ 2 - 1) ≠ 0 := by
    rw [Real.sqrt_ne_zero (le_of_lt hx2pos)]
    exact hx2pos.ne'
  have hs2 : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (le_of_lt hx2pos)
  have hf : HasDerivAt (fun z : ℝ => z ^ 2 - 1) (2 * x) x := by
    have h := (hasDerivAt_pow 2 x).sub_const 1
    simpa using h
  have hs : HasDerivAt (fun z : ℝ => Real.sqrt (z ^ 2 - 1)) (x / Real.sqrt (x ^ 2 - 1)) x := by
    have h0 := hf.sqrt hx2pos.ne'
    convert h0 using 1
    field_simp [hs0]
  have harctan0 := HasDerivAt.comp x (Real.hasDerivAt_arctan (Real.sqrt (x ^ 2 - 1))) hs
  have harctan : HasDerivAt (fun z : ℝ => Real.arctan (Real.sqrt (z ^ 2 - 1)))
      (1 / (x * Real.sqrt (x ^ 2 - 1))) x := by
    have h0 : HasDerivAt (fun z : ℝ => Real.arctan (Real.sqrt (z ^ 2 - 1)))
        (1 / (1 + Real.sqrt (x ^ 2 - 1) ^ 2) * (x / Real.sqrt (x ^ 2 - 1))) x := by
      simpa [Function.comp_def] using harctan0
    convert h0 using 1
    rw [hs2]
    field_simp [hx0, hs0]
    ring
  have hfirst : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * Real.arctan (Real.sqrt (z ^ 2 - 1)))
      (1 / (2 * x * Real.sqrt (x ^ 2 - 1))) x := by
    have h := harctan.const_mul (1 / 2 : ℝ)
    convert h using 1
    ring
  have hden : HasDerivAt (fun z : ℝ => 2 * z ^ 2) (4 * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul 2
    convert h using 1
    ring
  have hsec0 := hs.div hden (by positivity : 2 * x ^ 2 ≠ 0)
  have hsec : HasDerivAt (fun z : ℝ => Real.sqrt (z ^ 2 - 1) / (2 * z ^ 2))
      ((2 - x ^ 2) / (2 * x ^ 3 * Real.sqrt (x ^ 2 - 1))) x := by
    convert hsec0 using 1
    field_simp [hx0, hs0]
    rw [hs2]
    ring
  have hsum := hfirst.add hsec
  unfold integrand9_2
  convert hsum using 1
  · funext z
    unfold F9_2
    simp [Pi.add_apply]
  · field_simp [hx0, hs0]
    ring

private lemma F9_2_cont :
    ContinuousOn F9_2 (Set.Icc (1 : ℝ) (Real.sqrt 2)) := by
  intro x hx
  have hxpos : 0 < x := by linarith [hx.1]
  have hpos2 : 0 < x ^ 2 := by positivity
  have hd1 : ContinuousAt (fun z : ℝ => Real.sqrt (z ^ 2 - 1)) x := by fun_prop
  have hd2 : ContinuousAt (fun z : ℝ => Real.arctan (Real.sqrt (z ^ 2 - 1))) x := by fun_prop
  have hd3 : ContinuousAt (fun z : ℝ => 2 * z ^ 2) x := by fun_prop
  exact (((continuousAt_const.mul hd2).add
    (hd1.div hd3 (by positivity : (2 * x ^ 2) ≠ 0))).continuousWithinAt)

theorem p9_2 : p9_2_stmt := by
  unfold p9_2_stmt
  have hle : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) (Real.sqrt 2),
      HasDerivAt F9_2 (integrand9_2 x) x := by
    intro x hx
    exact F9_2_deriv x hx.1
  have hpos : ∀ x ∈ Set.Ioo (1 : ℝ) (Real.sqrt 2), 0 ≤ integrand9_2 x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    unfold integrand9_2
    have hx2 : 1 < x ^ 2 := by nlinarith [hx.1]
    have hspos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hx2])
    positivity
  have hcont_uIcc : ContinuousOn F9_2 (Set.uIcc (1 : ℝ) (Real.sqrt 2)) := by
    simpa [Set.uIcc_of_le hle] using F9_2_cont
  have hint : IntervalIntegrable integrand9_2 volume (1 : ℝ) (Real.sqrt 2) := by
    have hderiv' : ∀ x ∈ Set.Ioo (min (1 : ℝ) (Real.sqrt 2)) (max (1 : ℝ) (Real.sqrt 2)),
        HasDerivAt F9_2 (integrand9_2 x) x := by
      simpa [min_eq_left hle, max_eq_right hle] using hderiv
    have hpos' : ∀ x ∈ Set.Ioo (min (1 : ℝ) (Real.sqrt 2)) (max (1 : ℝ) (Real.sqrt 2)),
        0 ≤ integrand9_2 x := by
      simpa [min_eq_left hle, max_eq_right hle] using hpos
    exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont_uIcc hderiv' hpos'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle F9_2_cont hderiv hint]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt (Real.sqrt 2 ^ 2 - 1) = 1 := by
    rw [hsq2]
    norm_num
  have h0 : Real.sqrt ((1 : ℝ) ^ 2 - 1) = 0 := by norm_num
  unfold F9_2
  rw [h1, h0]
  simp [Real.arctan_one, Real.arctan_zero]
  norm_num
  ring

private noncomputable def F9_3 (x : ℝ) : ℝ :=
  -((20 : ℝ)⁻¹) * (x ^ 5)⁻¹ + ((80 : ℝ)⁻¹) * Real.log (1 + 4 * (x ^ 5)⁻¹)

set_option maxHeartbeats 600000 in
-- Algebraic simplification of the rational and logarithmic derivative needs extra heartbeats.
private lemma F9_3_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt F9_3 (integrand9_3 x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hpow0 : x ^ 5 ≠ 0 := pow_ne_zero 5 hx0
  have hargpos : 0 < 1 + 4 * (x ^ 5)⁻¹ := by
    have hp5pos : 0 < x ^ 5 := pow_pos hx 5
    have hinvpos : 0 < (x ^ 5)⁻¹ := inv_pos.mpr hp5pos
    linarith
  have hp : HasDerivAt (fun z : ℝ => z ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  have hinv : HasDerivAt (fun z : ℝ => (z ^ 5)⁻¹) (-(5 * x ^ 4) * ((x ^ 5)⁻¹) ^ 2) x := by
    have h1 : HasDerivAt ((fun y : ℝ => y⁻¹) ∘ fun z : ℝ => z ^ 5)
        ((-((x ^ 5) ^ 2)⁻¹) * (5 * x ^ 4)) x :=
      HasDerivAt.comp x (hasDerivAt_inv (x := x ^ 5) hpow0) hp
    convert h1 using 1
    · funext z
      simp
    · rw [inv_pow]
      ring
  have hu : HasDerivAt (fun z : ℝ => 1 + 4 * (z ^ 5)⁻¹)
      (4 * (-(5 * x ^ 4) * ((x ^ 5)⁻¹) ^ 2)) x := by
    have h := (hinv.const_mul 4).const_add 1
    simpa using h
  have hlog0 := HasDerivAt.comp x (Real.hasDerivAt_log hargpos.ne') hu
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + 4 * (z ^ 5)⁻¹))
      (1 / (1 + 4 * (x ^ 5)⁻¹) * (4 * (-(5 * x ^ 4) * ((x ^ 5)⁻¹) ^ 2))) x := by
    simpa [Function.comp_def] using hlog0
  have hfirst0 := hinv.const_mul (-((20 : ℝ)⁻¹))
  have hfirst : HasDerivAt (fun z : ℝ => -((20 : ℝ)⁻¹) * (z ^ 5)⁻¹)
      (-((20 : ℝ)⁻¹) * (-(5 * x ^ 4) * ((x ^ 5)⁻¹) ^ 2)) x := by
    simpa using hfirst0
  have hsecond0 := hlog.const_mul ((80 : ℝ)⁻¹)
  have hsecond : HasDerivAt (fun z : ℝ => ((80 : ℝ)⁻¹) * Real.log (1 + 4 * (z ^ 5)⁻¹))
      (((80 : ℝ)⁻¹) * (1 / (1 + 4 * (x ^ 5)⁻¹) * (4 * (-(5 * x ^ 4) * ((x ^ 5)⁻¹) ^ 2)))) x := by
    simpa using hsecond0
  have hsum := hfirst.add hsecond
  unfold F9_3 integrand9_3
  convert hsum using 1
  field_simp [hx0, hpow0, hargpos.ne']
  ring

set_option maxHeartbeats 600000 in
-- Combining FTC on [1, R] with the limit at infinity needs extra heartbeats.
theorem p9_3 : p9_3_stmt := by
  unfold p9_3_stmt
  have hcongr : ∀ᶠ R : ℝ in atTop,
      F9_3 R - F9_3 1 = (∫ x in (1 : ℝ)..R, integrand9_3 x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt F9_3 (integrand9_3 x) x := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      exact F9_3_deriv x (by linarith [hx.1])
    have hcont_int : ContinuousOn integrand9_3 (Set.uIcc (1 : ℝ) R) := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      have hxpos : 0 < x := by linarith [hx.1]
      have hden : 0 < x ^ 6 * (x ^ 5 + 4) := by positivity
      have hpoly : ContinuousAt (fun z : ℝ => z ^ 6 * (z ^ 5 + 4)) x := by fun_prop
      exact ((continuousAt_const.div hpoly hden.ne').continuousWithinAt)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable).symm
  have hF0 : Tendsto F9_3 atTop (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun R : ℝ => R ^ 5) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hinv5 : Tendsto (fun R : ℝ => (R ^ 5)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hpow
    have harg : Tendsto (fun R : ℝ => 1 + 4 * (R ^ 5)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h4 : Tendsto (fun R : ℝ => 4 * (R ^ 5)⁻¹) atTop (𝓝 (4 * 0)) :=
        (tendsto_const_nhds (x := (4 : ℝ))).mul hinv5
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add h4
      simpa using h
    have hlog : Tendsto (fun R : ℝ => Real.log (1 + 4 * (R ^ 5)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
      simpa [Function.comp_def] using h
    have hterm1 : Tendsto (fun R : ℝ => -((20 : ℝ)⁻¹) * (R ^ 5)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := -((20 : ℝ)⁻¹))).mul hinv5
      simpa using h
    have hterm2 : Tendsto (fun R : ℝ => ((80 : ℝ)⁻¹) * Real.log (1 + 4 * (R ^ 5)⁻¹))
        atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := ((80 : ℝ)⁻¹))).mul hlog
      simpa using h
    have h := hterm1.add hterm2
    unfold F9_3
    simpa using h
  have hlim : Tendsto (fun R : ℝ => F9_3 R - F9_3 1) atTop (𝓝 (0 - F9_3 1)) :=
    hF0.sub_const (F9_3 1)
  have hF1 : F9_3 1 = -(1 / 20 : ℝ) + (1 / 80 : ℝ) * Real.log 5 := by
    unfold F9_3
    norm_num
  have hlim' : Tendsto (fun R : ℝ => F9_3 R - F9_3 1) atTop
      (𝓝 (0 - (-(1 / 20 : ℝ) + (1 / 80 : ℝ) * Real.log 5))) := by
    simpa [hF1] using hlim
  have htarget : (0 : ℝ) - (-(1 / 20 : ℝ) + (1 / 80 : ℝ) * Real.log 5) =
      1 / 20 - Real.log 5 / 80 := by ring
  rw [htarget] at hlim'
  exact Tendsto.congr' hcongr hlim'

private lemma deriv_arctan_part9_4 (x : ℝ) :
    HasDerivAt (fun z : ℝ => (4 * Real.sqrt 3 / 9) * Real.arctan ((2 * z + 1) / Real.sqrt 3))
      (2 / (3 * (x ^ 2 + x + 1))) x := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]
  have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hqpos : 0 < x ^ 2 + x + 1 := by
    nlinarith [sq_nonneg (x + 1 / 2 : ℝ)]
  have hden : 1 + ((2 * x + 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 + x + 1) / 3 := by
    field_simp [hs3ne]
    rw [hs3]
    ring
  have hu : HasDerivAt (fun z : ℝ => (2 * z + 1) / Real.sqrt 3) (2 / Real.sqrt 3) x := by
    have h1 : HasDerivAt (fun z : ℝ => 2 * z + 1) 2 x := by
      have := (hasDerivAt_id x).const_mul 2
      simpa using this.add_const 1
    have h2 := h1.div_const (Real.sqrt 3)
    simpa using h2
  have ha0 := HasDerivAt.comp x (Real.hasDerivAt_arctan ((2 * x + 1) / Real.sqrt 3)) hu
  have ha : HasDerivAt (fun z : ℝ => Real.arctan ((2 * z + 1) / Real.sqrt 3))
      (1 / (1 + ((2 * x + 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3)) x := by
    simpa [Function.comp_def] using ha0
  have h3 := ha.const_mul (4 * Real.sqrt 3 / 9)
  have h3' : HasDerivAt
      (fun z : ℝ => (4 * Real.sqrt 3 / 9) * Real.arctan ((2 * z + 1) / Real.sqrt 3))
      (4 * Real.sqrt 3 / 9 *
        (1 / (1 + ((2 * x + 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3))) x := by
    simpa using h3
  convert h3' using 1
  rw [hden]
  field_simp [hs3ne, hqpos.ne']
  ring

private lemma deriv_rat_part9_4 (x : ℝ) :
    HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * (z + 1 / 2) / (z ^ 2 + z + 1))
      (1 / (x ^ 2 + x + 1) ^ 2 - 2 / (3 * (x ^ 2 + x + 1))) x := by
  have hqpos : 0 < x ^ 2 + x + 1 := by
    nlinarith [sq_nonneg (x + 1 / 2 : ℝ)]
  have hqne : x ^ 2 + x + 1 ≠ 0 := hqpos.ne'
  have hN : HasDerivAt (fun z : ℝ => z + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2)
  have hD : HasDerivAt (fun z : ℝ => z ^ 2 + z + 1) (2 * x + 1) x := by
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + z) (2 * x ^ 1 + 1) x :=
      (hasDerivAt_pow 2 x).add (hasDerivAt_id x)
    have h2 := h1.add_const 1
    simpa using h2
  have hdiv : HasDerivAt (fun z : ℝ => (z + 1 / 2) / (z ^ 2 + z + 1))
      ((1 * (x ^ 2 + x + 1) - (x + 1 / 2) * (2 * x + 1)) / (x ^ 2 + x + 1) ^ 2) x := by
    have h0 := hN.div hD hqne
    convert h0 using 1
  have hc0 : HasDerivAt (fun z : ℝ => (2 / 3 : ℝ) * (z + 1 / 2) / (z ^ 2 + z + 1))
      ((2 / 3 : ℝ) * ((1 * (x ^ 2 + x + 1) - (x + 1 / 2) * (2 * x + 1)) /
        (x ^ 2 + x + 1) ^ 2)) x := by
    have h0 := hdiv.const_mul (2 / 3 : ℝ)
    convert h0 using 1
    funext z
    ring
  convert hc0 using 1
  field_simp [hqne]
  ring

set_option maxHeartbeats 600000 in
-- Combining arctan and rational derivative parts with field_simp needs extra heartbeats.
theorem p9_4 : p9_4_stmt := by
  unfold p9_4_stmt
  intro x
  have hqpos : 0 < x ^ 2 + x + 1 := by
    nlinarith [sq_nonneg (x + 1 / 2 : ℝ)]
  have hqne : x ^ 2 + x + 1 ≠ 0 := hqpos.ne'
  have h1 := deriv_arctan_part9_4 x
  have h2 := deriv_rat_part9_4 x
  have hsum := h1.add h2
  change HasDerivAt antideriv9_4 (integrand9_4 x) x
  convert hsum using 1
  · funext z
    simp [Pi.add_apply, antideriv9_4]
  · unfold integrand9_4
    simp only [show (1 : ℝ) + x + x ^ 2 = x ^ 2 + x + 1 by ring]
    field_simp [hqne]
    ring

theorem p9 : p9_stmt := by
  unfold p9_stmt
  exact ⟨p9_1, p9_2, p9_3, p9_4⟩

end

end awesome_exams.ma117.final.y2021_fall.p9
