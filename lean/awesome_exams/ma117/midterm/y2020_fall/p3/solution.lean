module

public import awesome_exams.ma117.midterm.y2020_fall.p3.statement
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology
namespace awesome_exams.ma117.midterm.y2020_fall.p3

public section

theorem p3_1 : p3_1_stmt := by
  unfold p3_1_stmt
  have hdiff_eq : ∀ x : ℝ, 2 ≤ x →
      Real.sqrt (3 + x) - Real.sqrt (x + 1)
        = 2 / (Real.sqrt (3 + x) + Real.sqrt (x + 1)) := by
    intro x hx
    have h1 : 0 ≤ 3 + x := by linarith
    have h2 : 0 ≤ x + 1 := by linarith
    have hsum : Real.sqrt (3 + x) + Real.sqrt (x + 1) ≠ 0 := by positivity
    have hsq : Real.sqrt (3 + x) ^ 2 - Real.sqrt (x + 1) ^ 2 = 2 := by
      rw [Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
    have hmul : (Real.sqrt (3 + x) - Real.sqrt (x + 1)) *
        (Real.sqrt (3 + x) + Real.sqrt (x + 1)) = 2 := by
      calc (Real.sqrt (3 + x) - Real.sqrt (x + 1)) *
            (Real.sqrt (3 + x) + Real.sqrt (x + 1))
          = Real.sqrt (3 + x) ^ 2 - Real.sqrt (x + 1) ^ 2 := by ring
        _ = 2 := hsq
    rw [eq_div_iff hsum, hmul]
  have hnonneg : ∀ᶠ x : ℝ in atTop,
      0 ≤ (Real.sqrt (3 + x) - Real.sqrt (x + 1)) / (x ^ 2 + x - 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [hdiff_eq x hx]
    have h1 : 0 ≤ 3 + x := by linarith
    have h2 : 0 ≤ x + 1 := by linarith
    have hsum : 0 < Real.sqrt (3 + x) + Real.sqrt (x + 1) := by positivity
    have hden : 0 < x ^ 2 + x - 2 := by nlinarith
    positivity
  have hle : ∀ᶠ x : ℝ in atTop,
      (Real.sqrt (3 + x) - Real.sqrt (x + 1)) / (x ^ 2 + x - 2) ≤ 1 / x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h1 : 0 ≤ 3 + x := by linarith
    have h2 : 0 ≤ x + 1 := by linarith
    have hsum_ge : (2 : ℝ) ≤ Real.sqrt (3 + x) + Real.sqrt (x + 1) := by
      have ha : (2 : ℝ) ≤ Real.sqrt (3 + x) :=
        (Real.le_sqrt (by norm_num) h1).2 (by norm_num; linarith)
      have hb : (1 : ℝ) ≤ Real.sqrt (x + 1) :=
        (Real.le_sqrt (by norm_num) h2).2 (by norm_num; linarith)
      linarith
    have hnum : Real.sqrt (3 + x) - Real.sqrt (x + 1) ≤ 1 := by
      rw [hdiff_eq x hx]
      rw [div_le_one (by linarith)]
      exact hsum_ge
    have hden_pos : 0 < x ^ 2 + x - 2 := by nlinarith
    have hden : x ^ 2 ≤ x ^ 2 + x - 2 := by nlinarith
    have hxpos : 0 < x := by linarith
    have hxle : x ≤ x ^ 2 := by nlinarith
    calc (Real.sqrt (3 + x) - Real.sqrt (x + 1)) / (x ^ 2 + x - 2)
        ≤ 1 / (x ^ 2 + x - 2) := by
          exact div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ ≤ 1 / x ^ 2 := by
          exact one_div_le_one_div_of_le (by positivity) hden
      _ ≤ 1 / x := by
          exact one_div_le_one_div_of_le hxpos hxle
  have hlim : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [one_div] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hle

theorem p3_2 : p3_2_stmt := by
  unfold p3_2_stmt
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
        simpa using h0.div_const 2
      exact h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero hx (by norm_num : (2 : ℝ) ≠ 0)
  have hsinhalf :
      Tendsto (fun x : ℝ => Real.sin (x / 2) / (x / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have h1mcos :
      Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have hsq :
        Tendsto (fun x : ℝ => (Real.sin (x / 2) / (x / 2)) ^ 2) (𝓝[≠] (0 : ℝ))
          (𝓝 1) := by
      have h := hsinhalf.pow 2
      simpa using h
    have hmul : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2)) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
      have h := hsq.const_mul (1 / 2 : ℝ)
      simpa using h
    refine Filter.Tendsto.congr' ?_ hmul
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (x := x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      exact h
    rw [hcos]
    field_simp [hx]
    ring
  have hcoslim : Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using h
  have hcosne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.cos x ≠ 0 :=
    hcoslim.eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))
  have hsinne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    have h := Real.tendsto_sin_div_nhdsNE_zero.eventually
      (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))
    filter_upwards [h, self_mem_nhdsWithin] with x hx hx0
    intro hzero
    apply hx
    rw [hzero]
    simp
  have hcossq : Tendsto (fun x : ℝ => Real.cos x ^ 2 + Real.cos x + 1)
      (𝓝[≠] (0 : ℝ)) (𝓝 3) := by
    have h := ((hcoslim.pow 2).add hcoslim).add_const (1 : ℝ)
    convert h using 1
    norm_num
  have hinvcos : Tendsto (fun x : ℝ => 1 / (Real.cos x) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (hcoslim.pow 2).inv₀ (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
    simpa [one_div] using h
  have hxsin : Tendsto (fun x : ℝ => x / Real.sin x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (Real.sin x / x)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have h := Real.tendsto_sin_div_nhdsNE_zero.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      simpa using h
    refine Filter.Tendsto.congr' ?_ hinv
    filter_upwards [self_mem_nhdsWithin, hsinne] with x hx0 hsin0
    field_simp [hx0, hsin0]
  have hprod : Tendsto (fun x : ℝ =>
      ((1 - Real.cos x) / x ^ 2) * (Real.cos x ^ 2 + Real.cos x + 1) *
        (1 / (Real.cos x) ^ 2) * (x / Real.sin x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (3 / 2)) := by
    have h := ((h1mcos.mul hcossq).mul hinvcos).mul hxsin
    convert h using 1
    norm_num
  have hneg : Tendsto (fun x : ℝ =>
      -(((1 - Real.cos x) / x ^ 2) * (Real.cos x ^ 2 + Real.cos x + 1) *
        (1 / (Real.cos x) ^ 2) * (x / Real.sin x)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-3 / 2)) := by
    have h := hprod.neg
    convert h using 1
    norm_num
  refine Filter.Tendsto.congr' ?_ hneg
  filter_upwards [self_mem_nhdsWithin, hcosne, hsinne] with x hx0 hcos0 hsin0
  field_simp [hx0, hcos0, hsin0]
  ring

end

end awesome_exams.ma117.midterm.y2020_fall.p3
