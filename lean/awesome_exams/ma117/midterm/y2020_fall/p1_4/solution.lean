module

public import awesome_exams.ma117.midterm.y2020_fall.p1_4.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_4

open Filter Topology

public section

/-- Helper: (cos t - 1) / t^2 -> -1/2 on punctured neighborhood. -/
private lemma tendsto_cos_sub_one_div_sq :
    Tendsto (fun t : ℝ => (Real.cos t - 1) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) := by
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const 2).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_ne_zero ht (by norm_num)
  have hs : Tendsto (fun t : ℝ => Real.sin (t / 2) / (t / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have hs2 : Tendsto (fun t : ℝ => (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using hs.pow 2
  have heq : (fun t : ℝ => (-2 / 4 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      =ᶠ[𝓝[≠] (0 : ℝ)] fun t => (Real.cos t - 1) / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htr : t ≠ 0 := ht
    have htr2 : t / 2 ≠ 0 := div_ne_zero htr (by norm_num)
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      have hs := Real.sin_sq (t / 2)
      linarith
    rw [hcos]
    field_simp
    ring
  have hlim := hs2.const_mul (-2 / 4 : ℝ)
  have h2 := Filter.Tendsto.congr' heq hlim
  convert h2 using 1
  norm_num

/-- 第 1-4 题证明：A、B、C 在 `0` 可导，D 在 `0` 不可导。 -/
theorem p1_4 : p1_4_stmt := by
  have hC : DifferentiableAt ℝ (fun x : ℝ => Real.cos |x|) 0 := by
    have heq : (fun x : ℝ => Real.cos |x|) = Real.cos := by
      funext x
      exact Real.cos_abs x
    rw [heq]
    exact Real.differentiableAt_cos
  have hA : DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin |x|) 0 := by
    have heq : (fun x : ℝ => |x| * Real.sin |x|) = (fun x : ℝ => x * Real.sin x) := by
      funext x
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, Real.sin_neg]
        ring
    rw [heq]
    exact differentiableAt_id.mul Real.differentiableAt_sin
  have hB_deriv : HasDerivAt (fun x : ℝ => |x| * Real.sin (Real.sqrt |x|)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsqrt : Tendsto (fun t : ℝ => Real.sqrt |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have habs : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      have h := (Real.continuous_sqrt.tendsto 0).comp habs
      simpa [Function.comp_def] using h
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Real.sqrt |t| < ε :=
      (tendsto_nhdsWithin_of_tendsto_nhds hsqrt).eventually (eventually_lt_nhds hε)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hne
    have htr : t ≠ 0 := hne
    have hinvabs : abs (t⁻¹ * |t|) = 1 := by
      simp only [abs_mul, abs_inv, abs_abs]
      exact inv_mul_cancel₀ (abs_ne_zero.mpr htr)
    rw [Real.dist_eq, sub_zero]
    simp only [zero_add, abs_zero, Real.sqrt_zero, Real.sin_zero, mul_zero, sub_zero, smul_eq_mul]
    calc abs (t⁻¹ * (|t| * Real.sin (Real.sqrt |t|)))
        = abs (t⁻¹ * |t|) * abs (Real.sin (Real.sqrt |t|)) := by
          simp only [abs_mul, abs_abs]; ring
      _ = abs (Real.sin (Real.sqrt |t|)) := by rw [hinvabs, one_mul]
      _ ≤ abs (Real.sqrt |t|) := Real.abs_sin_le_abs
      _ = Real.sqrt |t| := abs_of_nonneg (Real.sqrt_nonneg _)
      _ < ε := ht
  have hB : DifferentiableAt ℝ (fun x : ℝ => |x| * Real.sin (Real.sqrt |x|)) 0 :=
    hB_deriv.differentiableAt
  have hD : ¬ DifferentiableAt ℝ (fun x : ℝ => Real.cos (Real.sqrt |x|)) 0 := by
    intro hd
    have hslope := hd.hasDerivAt.tendsto_slope
    let fD : ℝ → ℝ := fun x => Real.cos (Real.sqrt |x|)
    change Tendsto (slope fD 0) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv fD 0)) at hslope
    have hsqrtR : Tendsto (fun x : ℝ => Real.sqrt x)
        (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h := (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := hx
        exact ne_of_gt (Real.sqrt_pos_of_pos hx0)
    have hcompR : Tendsto (fun x : ℝ => (Real.cos (Real.sqrt x) - 1) / Real.sqrt x ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) := by
      simpa only [Function.comp_def] using tendsto_cos_sub_one_div_sq.comp hsqrtR
    have heqR : slope fD 0 =ᶠ[𝓝[>] (0 : ℝ)]
        fun x => (Real.cos (Real.sqrt x) - 1) / Real.sqrt x ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      rw [slope_def_field, Real.sq_sqrt (le_of_lt hx0)]
      have hfx : fD x = Real.cos (Real.sqrt x) := by simp [fD, abs_of_pos hx0]
      have hf0 : fD 0 = 1 := by simp [fD]
      rw [hfx, hf0]
      simp
    have hright : Tendsto (slope fD 0) (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) :=
      Filter.Tendsto.congr' heqR.symm hcompR
    have hsqrtL : Tendsto (fun x : ℝ => Real.sqrt (-x))
        (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun x : ℝ => Real.sqrt (-x)) := by fun_prop
        have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := hx
        exact ne_of_gt (Real.sqrt_pos_of_pos (neg_pos.mpr hx0))
    have hcompL : Tendsto (fun x : ℝ => (Real.cos (Real.sqrt (-x)) - 1) / Real.sqrt (-x) ^ 2)
        (𝓝[<] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) := by
      simpa only [Function.comp_def] using tendsto_cos_sub_one_div_sq.comp hsqrtL
    have heqL : (fun x => -((Real.cos (Real.sqrt (-x)) - 1) / Real.sqrt (-x) ^ 2))
        =ᶠ[𝓝[<] (0 : ℝ)] slope fD 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x < 0 := hx
      rw [slope_def_field, Real.sq_sqrt (le_of_lt (neg_pos.mpr hx0))]
      have hfx : fD x = Real.cos (Real.sqrt (-x)) := by simp [fD, abs_of_neg hx0]
      have hf0 : fD 0 = 1 := by simp [fD]
      rw [hfx, hf0]
      simp [div_neg]
    have hleft : Tendsto (slope fD 0) (𝓝[<] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      have hneg := hcompL.neg
      norm_num at hneg
      exact Filter.Tendsto.congr' heqL hneg
    have hsubR := (nhdsWithin_mono (0 : ℝ)
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    have hsubL := (nhdsWithin_mono (0 : ℝ)
      (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_lt hx))
    have e1 := tendsto_nhds_unique (hslope.mono_left hsubR) hright
    have e2 := tendsto_nhds_unique (hslope.mono_left hsubL) hleft
    linarith
  exact ⟨hA, hB, hC, hD⟩

end

end awesome_exams.ma117.midterm.y2020_fall.p1_4
