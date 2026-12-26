module

public import awesome_exams.ma117.midterm.y2020_fall.p1_1.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_1

open Filter Topology

public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  intro f
  have hf0 : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have habs : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < ε :=
      (tendsto_nhdsWithin_of_tendsto_nhds habs).eventually (eventually_lt_nhds hε)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hne
    have htr : t ≠ 0 := hne
    have hinvabs : abs (t⁻¹ * |t|) = 1 := by
      simp only [abs_mul, abs_inv, abs_abs]
      exact inv_mul_cancel₀ (abs_ne_zero.mpr htr)
    rw [Real.dist_eq, sub_zero]
    simp only [f, zero_add, abs_zero, Real.sin_zero, zero_mul, sub_zero, smul_eq_mul]
    calc abs (t⁻¹ * (|t| * Real.sin t))
        = abs (t⁻¹ * |t|) * abs (Real.sin t) := by
          rw [← mul_assoc, abs_mul]
      _ = abs (Real.sin t) := by rw [hinvabs, one_mul]
      _ ≤ abs t := Real.abs_sin_le_abs
      _ < ε := ht
  have hderiv0 : deriv f 0 = 0 := hf0.deriv
  refine ⟨hf0.differentiableAt, ?_⟩
  have hpos : ∀ x : ℝ, 0 < x → deriv f x = Real.sin x + x * Real.cos x := by
    intro x hx
    have hloc : f =ᶠ[𝓝 x] fun y : ℝ => y * Real.sin y := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi (0 : ℝ) from hx)] with y hy
      simp only [f, abs_of_pos (show (0 : ℝ) < y from hy)]
    have hd : HasDerivAt (fun y : ℝ => y * Real.sin y) (Real.sin x + x * Real.cos x) x := by
      have h1 := (hasDerivAt_id' (x := x)).mul (Real.hasDerivAt_sin x)
      convert h1 using 1
      ring
    exact (hd.congr_of_eventuallyEq hloc).deriv
  have hneg : ∀ x : ℝ, x < 0 → deriv f x = -(Real.sin x + x * Real.cos x) := by
    intro x hx
    have hloc : f =ᶠ[𝓝 x] fun y : ℝ => -y * Real.sin y := by
      filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Set.Iio (0 : ℝ) from hx)] with y hy
      have hy0 : y < 0 := hy
      simp only [f, abs_of_neg hy0]
    have hd : HasDerivAt (fun y : ℝ => -y * Real.sin y) (-(Real.sin x + x * Real.cos x)) x := by
      have h1 := (hasDerivAt_id' (x := x)).mul (Real.hasDerivAt_sin x)
      have h2 := h1.neg
      convert h2 using 1
      · funext y
        simp [Pi.neg_apply, Pi.mul_apply]
      · ring
    exact (hd.congr_of_eventuallyEq hloc).deriv
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope
  change Tendsto (slope (deriv f) 0) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) 0)) at hslope
  have hsubR : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx)
  have hsubL : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_lt hx)
  have hsR : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left hsubR
  have hcR : Tendsto (fun x : ℝ => Real.cos x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using h
  have hright : Tendsto (fun x : ℝ => Real.sin x / x + Real.cos x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := hsR.add hcR
    norm_num at h
    exact h
  have heqR : (fun x : ℝ => Real.sin x / x + Real.cos x) =ᶠ[𝓝[>] (0 : ℝ)] slope (deriv f) 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    rw [slope_def_field, hpos x hx0, hderiv0]
    field_simp [ne_of_gt hx0]
    ring
  have hright' : Tendsto (slope (deriv f) 0) (𝓝[>] (0 : ℝ)) (𝓝 2) :=
    Filter.Tendsto.congr' heqR hright
  have hsL : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[<] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left hsubL
  have hcL : Tendsto (fun x : ℝ => Real.cos x) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using h
  have hleft : Tendsto (fun x : ℝ => -(Real.sin x / x + Real.cos x)) (𝓝[<] (0 : ℝ)) (𝓝 (-2)) := by
    have h := hsL.add hcL
    have h2 := h.neg
    norm_num at h2
    exact Filter.Tendsto.congr (fun x : ℝ => by ring) h2
  have heqL : (fun x : ℝ => -(Real.sin x / x + Real.cos x)) =ᶠ[𝓝[<] (0 : ℝ)] slope (deriv f) 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x < 0 := hx
    rw [slope_def_field, hneg x hx0, hderiv0]
    field_simp [ne_of_lt hx0]
    ring
  have hleft' : Tendsto (slope (deriv f) 0) (𝓝[<] (0 : ℝ)) (𝓝 (-2)) :=
    Filter.Tendsto.congr' heqL hleft
  have e1 := tendsto_nhds_unique (hslope.mono_left hsubR) hright'
  have e2 := tendsto_nhds_unique (hslope.mono_left hsubL) hleft'
  linarith

end

end awesome_exams.ma117.midterm.y2020_fall.p1_1
