module

public import awesome_exams.ma117.midterm.y2024_fall.p5.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p5

open Filter Topology

public section

private lemma sqrt_four_add_two : Real.sqrt (3 + (1 : ℝ)) + 2 = 4 := by
  rw [show (3 + (1 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt
  have hpoly : Tendsto (fun x : ℝ => x ^ 3 + x ^ 2 + x + 1) (𝓝[≠] (1 : ℝ)) (𝓝 4) := by
    have hcont : Continuous (fun x : ℝ => x ^ 3 + x ^ 2 + x + 1) := by fun_prop
    have h := (hcont.tendsto (1 : ℝ)).mono_left
      (show 𝓝[≠] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
    convert h using 1
    norm_num
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (3 + x) + 2) (𝓝[≠] (1 : ℝ)) (𝓝 4) := by
    have hcont : Continuous (fun x : ℝ => Real.sqrt (3 + x) + 2) := by fun_prop
    have h := (hcont.tendsto (1 : ℝ)).mono_left
      (show 𝓝[≠] (1 : ℝ) ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
    have h4 : Real.sqrt (3 + (1 : ℝ)) + 2 = 4 := sqrt_four_add_two
    rwa [h4] at h
  have hev : (fun x : ℝ => (x ^ 4 - 1) / (Real.sqrt (3 + x) - 2)) =ᶠ[𝓝[≠] (1 : ℝ)]
      fun x : ℝ => (x ^ 3 + x ^ 2 + x + 1) * (Real.sqrt (3 + x) + 2) := by
    have hmem : Set.Ioo (0 : ℝ) 2 ∈ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hmem] with x hxmem hx
    have hxne : x ≠ 1 := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hxmem
    have h3x : 0 ≤ 3 + x := by linarith [hx.1]
    have hsq : Real.sqrt (3 + x) ^ 2 = 3 + x := Real.sq_sqrt h3x
    have hden : Real.sqrt (3 + x) - 2 ≠ 0 := by
      intro hzero
      have h2 : Real.sqrt (3 + x) = 2 := by linarith
      have h4 : 3 + x = 4 := by
        rw [h2] at hsq
        norm_num at hsq
        exact hsq.symm
      exact hxne (by linarith)
    rw [div_eq_iff hden]
    have hprod : (Real.sqrt (3 + x) - 2) * (Real.sqrt (3 + x) + 2) = x - 1 := by
      nlinarith [hsq]
    calc x ^ 4 - 1 = (x - 1) * (x ^ 3 + x ^ 2 + x + 1) := by ring
      _ = (Real.sqrt (3 + x) - 2) * (Real.sqrt (3 + x) + 2) * (x ^ 3 + x ^ 2 + x + 1) := by
            rw [hprod]
      _ = (x ^ 3 + x ^ 2 + x + 1) * (Real.sqrt (3 + x) + 2) * (Real.sqrt (3 + x) - 2) := by
            ring
  have hlim : Tendsto (fun x : ℝ => (x ^ 3 + x ^ 2 + x + 1) * (Real.sqrt (3 + x) + 2))
      (𝓝[≠] (1 : ℝ)) (𝓝 16) := by
    have h := hpoly.mul hsqrt
    convert h using 1
    norm_num
  exact Filter.Tendsto.congr' hev.symm hlim

theorem p5_2 : p5_2_stmt := by
  unfold p5_2_stmt
  have huinv : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 (0 : ℝ)) := tendsto_inv_atBot_zero
  have hu : Tendsto (fun x : ℝ => 1 / (2 * x)) atBot (𝓝 (0 : ℝ)) := by
    have h : (fun x : ℝ => 1 / (2 * x)) = fun x : ℝ => (1 / 2 : ℝ) * x⁻¹ := by
      funext x
      rw [one_div, mul_inv, one_div]
    rw [h]
    simpa using huinv.const_mul (1 / 2 : ℝ)
  have hunev : ∀ᶠ x : ℝ in atBot, 1 / (2 * x) ≠ 0 := by
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
    have hxne : x ≠ 0 := by linarith
    exact one_div_ne_zero (mul_ne_zero two_ne_zero hxne)
  have hu_ne : Tendsto (fun x : ℝ => 1 / (2 * x)) atBot (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu, ?_⟩
    filter_upwards [hunev] with x hx
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hx
  have hsinlim : Tendsto (fun x : ℝ => Real.sin (1 / (2 * x)) / (1 / (2 * x)))
      atBot (𝓝 (1 : ℝ)) := by
    have h := Real.tendsto_sin_div_nhdsNE_zero.comp hu_ne
    simpa [Function.comp_def] using h
  have h2024 : Tendsto (fun x : ℝ => (2024 : ℝ) / x) atBot (𝓝 (0 : ℝ)) := by
    have hfun : (fun x : ℝ => (2024 : ℝ) / x) = fun x : ℝ => (2024 : ℝ) * x⁻¹ := by
      funext x
      rw [div_eq_mul_inv]
    rw [hfun]
    convert huinv.const_mul (2024 : ℝ) using 1
    norm_num
  have hx2inv : Tendsto (fun x : ℝ => 1 / x ^ 2) atBot (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun x : ℝ => x⁻¹ * x⁻¹) atBot (𝓝 (0 * 0)) :=
      huinv.mul huinv
    have hfun : (fun x : ℝ => 1 / x ^ 2) = fun x : ℝ => x⁻¹ * x⁻¹ := by
      funext x
      rw [one_div, ← inv_pow, pow_two]
    rw [hfun]
    convert h using 1
    norm_num
  have hr : Tendsto (fun x : ℝ => 1 + 2024 / x + 1 / x ^ 2) atBot (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) + 2024 / x) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h2024
    have h2 := h1.add hx2inv
    convert h2 using 1
    norm_num
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (1 + 2024 / x + 1 / x ^ 2))
      atBot (𝓝 (1 : ℝ)) := by
    have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hr
    simpa [Function.comp_def] using h
  have hhalf : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * (Real.sin (1 / (2 * x)) / (1 / (2 * x))))
      atBot (𝓝 (-(1 / 2 : ℝ) * 1)) :=
    tendsto_const_nhds.mul hsinlim
  have hfinal : Tendsto
      (fun x : ℝ => (-(1 / 2 : ℝ) * (Real.sin (1 / (2 * x)) / (1 / (2 * x)))) /
        Real.sqrt (1 + 2024 / x + 1 / x ^ 2))
      atBot (𝓝 ((-(1 / 2 : ℝ) * 1) / 1)) :=
    hhalf.div hsqrt one_ne_zero
  have hev : (fun x : ℝ => (x ^ 2 * Real.sin (1 / (2 * x))) / Real.sqrt (x ^ 2 + 2024 * x + 1))
      =ᶠ[atBot]
      fun x : ℝ => (-(1 / 2 : ℝ) * (Real.sin (1 / (2 * x)) / (1 / (2 * x)))) /
        Real.sqrt (1 + 2024 / x + 1 / x ^ 2) := by
    filter_upwards [eventually_lt_atBot (-2025 : ℝ)] with x hx
    have hxneg : x < 0 := by linarith
    have hxne : x ≠ 0 := by linarith
    have hprod : 0 < x * (x + 2024) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hqpos : 0 < x ^ 2 + 2024 * x + 1 := by nlinarith [hprod]
    have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hxne
    have hr_eq : 1 + 2024 / x + 1 / x ^ 2 = (x ^ 2 + 2024 * x + 1) / x ^ 2 := by
      field_simp [hxne]
    have hrpos : 0 < 1 + 2024 / x + 1 / x ^ 2 := by
      rw [hr_eq]
      exact div_pos hqpos hx2pos
    have hx2eq : x ^ 2 * (1 + 2024 / x + 1 / x ^ 2) = x ^ 2 + 2024 * x + 1 := by
      field_simp [hxne]
    have hsqrt_eq : Real.sqrt (x ^ 2 + 2024 * x + 1) =
        -x * Real.sqrt (1 + 2024 / x + 1 / x ^ 2) := by
      rw [← hx2eq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_neg hxneg]
    rw [hsqrt_eq]
    have hsne : Real.sqrt (1 + 2024 / x + 1 / x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
    have hune : (1 / (2 * x)) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hxne)
    field_simp [hxne, hsne, hune]
  have hlim : Tendsto
      (fun x : ℝ => (-(1 / 2 : ℝ) * (Real.sin (1 / (2 * x)) / (1 / (2 * x)))) /
        Real.sqrt (1 + 2024 / x + 1 / x ^ 2))
      atBot (𝓝 (-(1 : ℝ) / 2)) := by
    convert hfinal using 1
    norm_num
  exact Filter.Tendsto.congr' hev.symm hlim

end

end awesome_exams.ma117.midterm.y2024_fall.p5
