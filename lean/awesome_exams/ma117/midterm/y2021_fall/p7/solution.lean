module

public import awesome_exams.ma117.midterm.y2021_fall.p7.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p7

open Filter Topology MeasureTheory Set

public section

theorem p7_1 : p7_1_stmt := by
  unfold p7_1_stmt
  let L : Filter ℝ := nhdsWithin (1 : ℝ) (Set.Ioi 0 \ {1})
  change Tendsto (fun x : ℝ =>
      (1 - Real.sqrt x) * (1 - x ^ ((1 : ℝ) / 3)) / (1 - x ^ 2) ^ 2)
    L (𝓝 (1 / 24))
  have hL_le : L ≤ 𝓝[≠] (1 : ℝ) := by
    apply nhdsWithin_mono
    intro x hx
    exact hx.2
  let A : ℝ → ℝ := fun x => (1 - Real.sqrt x) / (1 - x)
  let B : ℝ → ℝ := fun x => (1 - x ^ ((1 : ℝ) / 3)) / (1 - x)
  let C : ℝ → ℝ := fun x => (1 - x) ^ 2 / (1 - x ^ 2) ^ 2
  have hA : Tendsto A L (𝓝 (1 / 2)) := by
    have hbase := (Real.hasDerivAt_sqrt (x := (1 : ℝ)) (by norm_num)).tendsto_slope
    have hbase' : Tendsto (slope Real.sqrt 1) L (𝓝 (1 / 2)) := by
      simpa [Real.sqrt_one] using hbase.mono_left hL_le
    have hAeq : A = slope Real.sqrt 1 := by
      funext x
      by_cases hx : x = 1
      · subst x
        simp [A, slope, Real.sqrt_one]
      · rw [slope_def_field, Real.sqrt_one]
        dsimp only [A]
        have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
        field_simp [h1, h2]
        ring
    rw [hAeq]
    exact hbase'
  have hB : Tendsto B L (𝓝 (1 / 3)) := by
    have hbase := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := (1 : ℝ) / 3)
      (Or.inl (by norm_num))).tendsto_slope
    have hbase' : Tendsto (slope (fun x : ℝ => x ^ ((1 : ℝ) / 3)) 1) L (𝓝 (1 / 3)) := by
      simpa [Real.one_rpow] using hbase.mono_left hL_le
    have hBeq : B = slope (fun x : ℝ => x ^ ((1 : ℝ) / 3)) 1 := by
      funext x
      by_cases hx : x = 1
      · subst x
        simp [B, slope, Real.one_rpow]
      · rw [slope_def_field, Real.one_rpow]
        dsimp only [B]
        have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
        field_simp [h1, h2]
        ring
    rw [hBeq]
    exact hbase'
  have hC : Tendsto C L (𝓝 (1 / 4)) := by
    have hcont : ContinuousAt (fun x : ℝ => 1 / (1 + x) ^ 2) 1 := by
      apply ContinuousAt.div
      · exact continuousAt_const
      · fun_prop
      · norm_num
    have hlim : Tendsto (fun x : ℝ => 1 / (1 + x) ^ 2) L (𝓝 (1 / 4)) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds : L ≤ 𝓝 (1 : ℝ))
      convert h using 1
      norm_num
    have heq : C =ᶠ[L] fun x : ℝ => 1 / (1 + x) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : x ≠ 1 := hx.2
      have hxpos : 0 < x := hx.1
      have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have h2 : 1 + x ≠ 0 := by positivity
      have h3 : 1 - x ^ 2 ≠ 0 := by
        have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
        rw [this]
        exact mul_ne_zero h1 h2
      dsimp only [C]
      field_simp [h1, h2, h3]
      ring
    exact Filter.Tendsto.congr' heq.symm hlim
  have hFeq : (fun x : ℝ =>
        (1 - Real.sqrt x) * (1 - x ^ ((1 : ℝ) / 3)) / (1 - x ^ 2) ^ 2) =ᶠ[L]
      fun x => A x * B x * C x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : x ≠ 1 := hx.2
    have hxpos : 0 < x := hx.1
    have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have h2 : 1 + x ≠ 0 := by positivity
    have h3 : 1 - x ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [this]
      exact mul_ne_zero h1 h2
    dsimp only [A, B, C]
    field_simp [h1, h2, h3]
  have hprod : Tendsto (fun x => A x * B x * C x) L (𝓝 ((1 / 2) * (1 / 3) * (1 / 4))) :=
    (hA.mul hB).mul hC
  have hprod' : Tendsto (fun x => A x * B x * C x) L (𝓝 (1 / 24)) := by
    convert hprod using 1
    norm_num
  exact Filter.Tendsto.congr' hFeq.symm hprod'

theorem p7_2 : p7_2_stmt := by
  unfold p7_2_stmt
  let L : Filter ℝ := 𝓝[≠] (0 : ℝ)
  change Tendsto (fun x : ℝ =>
      (Real.tan x - Real.sin x) / Real.sin (x ^ 3)) L (𝓝 (1 / 2))
  have hsin : Tendsto (fun x : ℝ => Real.sin x / x) L (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have hcos_tendsto : Tendsto Real.cos L (𝓝 (1 : ℝ)) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : L ≤ 𝓝 (0 : ℝ)))
  have hcos_ne : ∀ᶠ x in L, Real.cos x ≠ 0 := by
    have h := hcos_tendsto.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
    exact h
  have hcos : Tendsto (fun x : ℝ => 1 / Real.cos x) L (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (Real.cos x)⁻¹) L (𝓝 1) := by
      simpa using hcos_tendsto.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [one_div] using hinv
  have hhalf : Tendsto (fun x : ℝ => x / 2) L L := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun x : ℝ => x / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ => x / 2) := by fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero hx (by norm_num)
  have hsin_half : Tendsto (fun x : ℝ => Real.sin (x / 2) / (x / 2)) L (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hcos2 : Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) L (𝓝 (1 / 2)) := by
    have hhalfcos : Tendsto (fun x : ℝ => (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2)
        L (𝓝 ((1 / 2) * (1 : ℝ) ^ 2)) :=
      (hsin_half.pow 2).const_mul (1 / 2)
    have hlim : Tendsto (fun x : ℝ => (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2)
        L (𝓝 (1 / 2)) := by
      simpa using hhalfcos
    have heq : (fun x : ℝ => (1 - Real.cos x) / x ^ 2) =ᶠ[L]
        fun x : ℝ => (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      have hx2 : x / 2 ≠ 0 := div_ne_zero hx0 (by norm_num)
      have hsinhalf : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
        have h := Real.sin_sq_eq_half_sub (x / 2)
        simpa [show 2 * (x / 2) = x by ring] using h
      have hnum : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
      rw [hnum]
      field_simp [hx0, hx2]
    exact Filter.Tendsto.congr' heq.symm hlim
  have hcube : Tendsto (fun x : ℝ => x ^ 3) L L := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun x : ℝ => x ^ 3) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hc : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_ne_zero 3 hx
  have hsin3div : Tendsto (fun x : ℝ => Real.sin (x ^ 3) / (x ^ 3)) L (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hcube
  have hsin3 : Tendsto (fun x : ℝ => x ^ 3 / Real.sin (x ^ 3)) L (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (Real.sin (x ^ 3) / (x ^ 3))⁻¹) L (𝓝 1) := by
      simpa using hsin3div.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    exact Filter.Tendsto.congr (fun x => by rw [inv_div]) hinv
  have hsin3_ne : ∀ᶠ x in L, Real.sin (x ^ 3) ≠ 0 := by
    have hne : ∀ᶠ x in L, Real.sin (x ^ 3) / (x ^ 3) ≠ 0 :=
      hsin3div.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
    filter_upwards [hne] with x hx
    intro hzero
    apply hx
    simp [hzero]
  have hFeq : (fun x : ℝ => (Real.tan x - Real.sin x) / Real.sin (x ^ 3)) =ᶠ[L]
      fun x => (Real.sin x / x) * ((1 - Real.cos x) / x ^ 2) *
        (x ^ 3 / Real.sin (x ^ 3)) * (1 / Real.cos x) := by
    filter_upwards [self_mem_nhdsWithin, hcos_ne, hsin3_ne] with x hx0 hcosx hsinx
    have hx0' : x ≠ 0 := hx0
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0'
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hx0', hx2, hcosx, hsinx]
  have hprod : Tendsto (fun x : ℝ => (Real.sin x / x) * ((1 - Real.cos x) / x ^ 2) *
        (x ^ 3 / Real.sin (x ^ 3)) * (1 / Real.cos x)) L
      (𝓝 (((1 : ℝ) * (1 / 2)) * 1 * 1)) :=
    ((hsin.mul hcos2).mul hsin3).mul hcos
  have hprod' : Tendsto (fun x : ℝ => (Real.sin x / x) * ((1 - Real.cos x) / x ^ 2) *
        (x ^ 3 / Real.sin (x ^ 3)) * (1 / Real.cos x)) L (𝓝 (1 / 2)) := by
    convert hprod using 1
    norm_num
  exact Filter.Tendsto.congr' hFeq.symm hprod'

end

end awesome_exams.ma117.midterm.y2021_fall.p7
