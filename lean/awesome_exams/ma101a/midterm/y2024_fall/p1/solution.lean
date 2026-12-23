module

public import awesome_exams.ma101a.midterm.y2024_fall.p1.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  have hbase : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) := by
    simpa using Real.tendsto_one_add_div_pow_exp (1 : ℝ)
  have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using h
  have hpow :
      Tendsto (fun n : ℕ => ((1 + 1 / (n : ℝ)) ^ n) ^ 3) atTop (𝓝 ((Real.exp 1) ^ 3)) :=
    hbase.pow 3
  have hprod :
      Tendsto (fun n : ℕ => ((1 + 1 / (n : ℝ)) ^ n) ^ 3 * (1 + 1 / (n : ℝ)))
        atTop (𝓝 ((Real.exp 1) ^ 3 * 1)) :=
    hpow.mul h1
  have hprod' :
      Tendsto (fun n : ℕ => ((1 + 1 / (n : ℝ)) ^ n) ^ 3 * (1 + 1 / (n : ℝ)))
        atTop (𝓝 (Real.exp 3)) := by
    simpa using hprod
  have heq :
      (fun n : ℕ => ((1 + 1 / (n : ℝ)) ^ n) ^ 3 * (1 + 1 / (n : ℝ)))
        =ᶠ[atTop]
      (fun n : ℕ => Real.rpow (1 + 1 / (n : ℝ)) (3 * (n : ℝ) + 1)) := by
    filter_upwards with n
    have hcast : 3 * (n : ℝ) + 1 = ((3 * n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Real.rpow_eq_pow, Real.rpow_natCast, pow_add, pow_one]
    rw [show 3 * n = n * 3 by ring, pow_mul]
  exact hprod'.congr' heq

theorem p1_2 : p1_2_stmt := by
  intro x hxpos
  have hx : x ≠ 0 := hxpos.ne'
  have hden : x + 1 / x ≠ 0 := by
    intro h
    have hmul : (x + 1 / x) * x = x ^ 2 + 1 := by
      field_simp [hx]
    rw [h, zero_mul] at hmul
    have hx2 : 0 < x ^ 2 + 1 := by positivity
    linarith
  have h_inner : HasDerivAt (fun y : ℝ => y + 1 / y) (1 + -(x ^ 2)⁻¹) x := by
    convert (hasDerivAt_id x).add (hasDerivAt_inv hx) using 1
    ext y
    simp [one_div]
  have h_comp := (Real.hasDerivAt_log hden).comp x h_inner
  have hval :
      (x + 1 / x)⁻¹ * (1 + -(x ^ 2)⁻¹) = (x ^ 2 - 1) / (x * (x ^ 2 + 1)) := by
    have hx2 : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hx, hden, hx2]
    ring
  rw [show (x + 1 / x)⁻¹ * (1 + -(x ^ 2)⁻¹) = (x ^ 2 - 1) / (x * (x ^ 2 + 1)) from hval]
    at h_comp
  unfold f1_2
  exact h_comp

private lemma hasDerivAt_abs_cube (t : ℝ) :
    HasDerivAt (fun u : ℝ => |u| ^ 3) (3 * t * |t|) t := by
  have h := hasDerivAt_abs_rpow t (p := 3) (by norm_num)
  have hfun : (fun u : ℝ => |u| ^ 3) = (fun u : ℝ => |u| ^ (3 : ℝ)) := by
    ext u
    exact (Real.rpow_natCast |u| 3).symm
  rw [hfun]
  convert h using 1
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  ring

theorem p1_3 : p1_3_stmt := by
  intro x
  have hsin : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
  have hcube := hasDerivAt_abs_cube (Real.sin x)
  have h : HasDerivAt (fun y : ℝ => |Real.sin y| ^ 3)
      (3 * Real.sin x * |Real.sin x| * Real.cos x) x := by
    simpa [Function.comp_def, mul_assoc] using hcube.comp x hsin
  unfold f1_3
  exact h

theorem p1_4 : p1_4_stmt := by
  have hpi : Real.pi / 2 ≠ 0 := by
    have h : 0 < Real.pi / 2 := by positivity
    exact ne_of_gt h
  have hlog : ContinuousAt Real.log (Real.pi / 2) := Real.continuousAt_log hpi
  have harctan : Tendsto (fun x : ℝ => Real.arctan x) atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun x : ℝ => Real.log (Real.arctan x)) atTop
      (𝓝 (Real.log (Real.pi / 2))) := hlog.tendsto.comp harctan
  simpa [Function.comp_def] using h

theorem p1_5 : p1_5_stmt := by
  intro x hx
  have hnum : HasDerivAt (fun y : ℝ => Real.exp y * Real.arctan y)
      (Real.exp x * Real.arctan x + Real.exp x * (1 + x ^ 2)⁻¹) x := by
    convert (Real.hasDerivAt_exp x).mul (Real.hasDerivAt_arctan' x) using 1
  have hdiv : HasDerivAt (fun y : ℝ => Real.exp y * Real.arctan y / y)
      (((Real.exp x * Real.arctan x + Real.exp x * (1 + x ^ 2)⁻¹) * x
        - Real.exp x * Real.arctan x * 1) / x ^ 2) x := by
    convert hnum.div (hasDerivAt_id x) hx using 1
    · ext y
      rfl
    · simp
  have hval :
      (((Real.exp x * Real.arctan x + Real.exp x * (1 + x ^ 2)⁻¹) * x
        - Real.exp x * Real.arctan x * 1) / x ^ 2)
      = Real.exp x * ((x - 1) * Real.arctan x + x / (1 + x ^ 2)) / x ^ 2 := by
    have hx2 : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hx, hx2]
    ring
  rw [show (((Real.exp x * Real.arctan x + Real.exp x * (1 + x ^ 2)⁻¹) * x
        - Real.exp x * Real.arctan x * 1) / x ^ 2)
      = Real.exp x * ((x - 1) * Real.arctan x + x / (1 + x ^ 2)) / x ^ 2 from hval] at hdiv
  unfold f1_5
  exact hdiv

theorem p1_6 : p1_6_stmt := by
  have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), -Real.pi < x ∧ x < Real.pi := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), -Real.pi < x :=
      Ioi_mem_nhds (by linarith [Real.pi_pos])
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < Real.pi :=
      Iio_mem_nhds (by linarith [Real.pi_pos])
    exact h1.and h2
  have hsin_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hxint
    have hx0' : x ≠ 0 := by simpa using hx0
    intro hsin0
    exact hx0' ((Real.sin_eq_zero_iff_of_lt_of_lt hxint.1 hxint.2).mp hsin0)
  have hcos_ne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 1 - Real.cos x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hxint
    have hx0' : x ≠ 0 := by simpa using hx0
    have hx2pi1 : -(2 * Real.pi) < x := by linarith [Real.pi_pos, hxint.1]
    have hx2pi2 : x < 2 * Real.pi := by linarith [Real.pi_pos, hxint.2]
    intro h
    have hcos1 : Real.cos x = 1 := by linarith
    exact hx0' ((Real.cos_eq_one_iff_of_lt_of_lt hx2pi1 hx2pi2).mp hcos1)
  have hsq : Tendsto (fun x : ℝ => Real.sin x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun x : ℝ => Real.sin x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        ((Real.continuous_sin.pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      exact h
    · filter_upwards [hsin_ne] with x hx
      exact pow_ne_zero 2 hx
  have hF1 : Tendsto (fun x : ℝ => Real.sin (Real.sin x ^ 2) / Real.sin x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hsq
  have hF2 : Tendsto (fun x : ℝ => (Real.sin x / x) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.tendsto_sin_div_nhdsNE_zero.pow 2)
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        ((continuous_id.div_const 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
      exact h
    · filter_upwards [self_mem_nhdsWithin] with x hx0
      have hx0' : x ≠ 0 := by simpa using hx0
      exact div_ne_zero hx0' two_ne_zero
  have hst : Tendsto (fun x : ℝ => Real.sin (x / 2) / (x / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hF3 : Tendsto (fun x : ℝ => x ^ 2 / (1 - Real.cos x)) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have hsqhalf : Tendsto (fun x : ℝ => (Real.sin (x / 2) / (x / 2)) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa using hst.pow 2
    have hlim : Tendsto (fun x : ℝ => 2 / (Real.sin (x / 2) / (x / 2)) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div hsqhalf (by norm_num : (1 : ℝ) ≠ 0)
      have hfun : ((fun _ : ℝ => (2 : ℝ)) / fun x : ℝ => (Real.sin (x / 2) / (x / 2)) ^ 2)
          = fun x : ℝ => 2 / (Real.sin (x / 2) / (x / 2)) ^ 2 := by
        ext x
        rfl
      rw [hfun] at h
      simpa using h
    have heq : (fun x : ℝ => 2 / (Real.sin (x / 2) / (x / 2)) ^ 2)
        =ᶠ[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x ^ 2 / (1 - Real.cos x)) := by
      filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hxint
      have hx0' : x ≠ 0 := by simpa using hx0
      have hxhalf : x / 2 ≠ 0 := div_ne_zero hx0' two_ne_zero
      have hpi1 : -Real.pi < x / 2 := by linarith [Real.pi_pos, hxint.1]
      have hpi2 : x / 2 < Real.pi := by linarith [Real.pi_pos, hxint.2]
      have hsinhalf : Real.sin (x / 2) ≠ 0 := by
        intro hsin0
        exact hxhalf ((Real.sin_eq_zero_iff_of_lt_of_lt hpi1 hpi2).mp hsin0)
      have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        have h := Real.cos_two_mul_eq_one_sub (x / 2)
        rw [show 2 * (x / 2) = x by ring] at h
        linarith
      rw [hcos]
      field_simp [hxhalf, hsinhalf]
    exact hlim.congr' heq
  have hprod :
      Tendsto (fun x : ℝ =>
        (Real.sin (Real.sin x ^ 2) / Real.sin x ^ 2) * (Real.sin x / x) ^ 2
          * (x ^ 2 / (1 - Real.cos x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have h := (hF1.mul hF2).mul hF3
    simpa using h
  have heq :
      (fun x : ℝ =>
        (Real.sin (Real.sin x ^ 2) / Real.sin x ^ 2) * (Real.sin x / x) ^ 2
          * (x ^ 2 / (1 - Real.cos x)))
        =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => Real.sin (Real.sin x ^ 2) / (1 - Real.cos x)) := by
    filter_upwards [self_mem_nhdsWithin, hsin_ne, hcos_ne] with x hx0 hsin hcos
    have hx0' : x ≠ 0 := by simpa using hx0
    have hsin2 : Real.sin x ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0'
    field_simp [hx0', hsin, hsin2, hcos, hx2]
  exact hprod.congr' heq

theorem p1 : p1_stmt := ⟨p1_1, p1_2, p1_3, p1_4, p1_5, p1_6⟩

end

end awesome_exams.ma101a.midterm.y2024_fall.p1
