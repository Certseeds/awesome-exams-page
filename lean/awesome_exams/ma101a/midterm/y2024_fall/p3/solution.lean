module

public import awesome_exams.ma101a.midterm.y2024_fall.p3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2024_fall.p3

open Filter
open scoped Topology

public section

theorem p3_1 : p3_1_stmt := by
  change HasDerivAt f 0 0
  rw [hasDerivAt_iff_tendsto_slope]
  -- 在 `y ≠ 0` 处，差商 `slope f 0 y = (f y - f 0) / (y - 0) = y * sin (1 / y)`。
  have h_slope_eq :
      slope f 0 =ᶠ[𝓝[≠] (0 : ℝ)] (fun y : ℝ => y * Real.sin (1 / y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    rw [slope_def_field]
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : f y = y ^ 2 * Real.sin (1 / y) := by simp [f, hy0]
    rw [hf0, hfy]
    field_simp [hy0]
    ring
  -- 由 `|y * sin (1 / y)| ≤ |y|` 与夹逼定理得差商趋于 `0`。
  have h_rhs :
      Tendsto (fun y : ℝ => y * Real.sin (1 / y)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y : ℝ => ‖y‖) (fun y => ?_) ?_
    · rw [norm_mul]
      have hsin : ‖Real.sin (1 / y)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      calc
        ‖y‖ * ‖Real.sin (1 / y)‖ ≤ ‖y‖ * 1 :=
          mul_le_mul_of_nonneg_left hsin (norm_nonneg y)
        _ = ‖y‖ := mul_one _
    · have hnorm : Tendsto (fun y : ℝ => ‖y‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : ℝ))
      exact hnorm.mono_left nhdsWithin_le_nhds
  exact Filter.Tendsto.congr' h_slope_eq.symm h_rhs

theorem p3_2 : p3_2_stmt := by
  -- 对任意 `x ≠ 0`，局部有 `f y = y ^ 2 * sin (1 / y)`，
  -- 由乘积/链式法则得 `deriv f x = 2 * x * sin (1 / x) - cos (1 / x)`。
  have hderiv_ne :
      ∀ x : ℝ, x ≠ 0 →
        deriv f x = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
    intro x hx
    have hf_eq : f =ᶠ[𝓝 x] (fun y : ℝ => y ^ 2 * Real.sin (1 / y)) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp [f, hy]
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (1 / y))
        (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (1 / x)).comp x hinv
    have hprod := hsq.mul hsin
    have hderiv_eq :
        2 * x * Real.sin (1 / x) + x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹)) =
          2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      calc
        2 * x * Real.sin (1 / x) +
            x ^ 2 * (Real.cos (1 / x) * (-(x ^ 2)⁻¹))
            = 2 * x * Real.sin (1 / x) -
                x ^ 2 * (x ^ 2)⁻¹ * Real.cos (1 / x) := by ring
        _ = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
          rw [mul_inv_cancel₀ hx2, one_mul]
    have hderiv :
        HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (1 / y))
          (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x :=
      hprod.congr_deriv hderiv_eq
    exact (hderiv.congr_of_eventuallyEq hf_eq).deriv
  -- `deriv f 0 = 0` 由 3-1 的 `HasDerivAt` 得到。
  have hderiv_zero : deriv f (0 : ℝ) = 0 := p3_1.deriv
  -- 取序列 `x k = 1 / (2 * π * (k + 1)) → 0`，其导数恒为 `-1`。
  let a : ℕ → ℝ := fun k => 1 / (2 * Real.pi * ((k : ℝ) + 1))
  have hden_pos : ∀ k : ℕ, 0 < 2 * Real.pi * ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    exact mul_pos hpi hk
  have ha_ne : ∀ k : ℕ, a k ≠ 0 := by
    intro k
    exact one_div_ne_zero (hden_pos k).ne'
  have ha_tendsto : Tendsto a atTop (𝓝 (0 : ℝ)) := by
    have hk : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have hk' : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
      simpa using hk
    have hden : Tendsto (fun k : ℕ => 2 * Real.pi * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi) hk'
    have hinv :
        Tendsto (fun k : ℕ => (2 * Real.pi * ((k : ℝ) + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hden
    have ha_eq : a = fun k : ℕ => (2 * Real.pi * ((k : ℝ) + 1))⁻¹ := by
      funext k
      simp [a, one_div]
    rw [ha_eq]
    exact hinv
  have hderiv_a : ∀ k : ℕ, deriv f (a k) = -1 := by
    intro k
    have h1div : (1 : ℝ) / a k = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [a, one_div_div, div_one]
      push_cast
      ring
    have hsin : Real.sin (1 / a k) = 0 := by
      rw [h1div]
      simpa using Real.sin_add_nat_mul_two_pi (0 : ℝ) (k + 1)
    have hcos : Real.cos (1 / a k) = 1 := by
      rw [h1div]
      exact Real.cos_nat_mul_two_pi (k + 1)
    rw [hderiv_ne (a k) (ha_ne k), hsin, hcos]
    ring
  have hseq_eq : (fun k : ℕ => deriv f (a k)) = fun _ => (-1 : ℝ) := by
    funext k
    exact hderiv_a k
  have hseq_tendsto : Tendsto (fun k : ℕ => deriv f (a k)) atTop (𝓝 (-1)) := by
    rw [hseq_eq]
    exact tendsto_const_nhds
  -- 若 `deriv f` 在 `0` 处连续，则沿 `a k → 0` 应有 `deriv f (a k) → deriv f 0 = 0`，
  -- 与 `deriv f (a k) = -1` 矛盾。
  intro hc
  have hcomp : Tendsto (fun k : ℕ => deriv f (a k)) atTop (𝓝 (deriv f 0)) := by
    simpa only [Function.comp_def] using hc.tendsto.comp ha_tendsto
  have huniq : deriv f 0 = -1 := tendsto_nhds_unique hcomp hseq_tendsto
  rw [hderiv_zero] at huniq
  norm_num at huniq

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma101a.midterm.y2024_fall.p3
