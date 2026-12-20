module

public import awesome_exams.ma117.final.y2019_fall.p12.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p12

open Filter
open scoped Topology

public section

theorem p12 : p12_stmt := by
  intro I g hIopen h0 hconv hdiff hFE hcont0 hlim0
  have hdiff0 : DifferentiableAt ℝ g 0 := hdiff.differentiableAt (hIopen.mem_nhds h0)
  have hg0 : g 0 = 0 :=
    (tendsto_nhds_unique hcont0 (hdiff0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm
  have hg_deriv : ∀ x ∈ I, HasDerivAt g (1 + g x ^ 2) x := by
    intro x hx
    have ht : Tendsto (fun h : ℝ => x + h) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous (fun h : ℝ => x + h) := by fun_prop
      have := (hc.continuousAt (x := (0 : ℝ))).tendsto
      simpa using this.mono_left nhdsWithin_le_nhds
    have hxI_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), x + h ∈ I :=
      ht.eventually (hIopen.mem_nhds hx)
    have h0I_ev : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), h ∈ I :=
      eventually_nhdsWithin_of_eventually_nhds (hIopen.mem_nhds h0)
    have hden_lim : Tendsto (fun h : ℝ => 1 - g x * g h) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds
      have h2 := h1.sub (hcont0.const_mul (g x))
      simpa using h2
    have hnum_lim : Tendsto (fun h : ℝ => (g h / h) * (1 + g x ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 + g x ^ 2)) := by
      have h := hlim0.mul_const (1 + g x ^ 2)
      simpa using h
    have hlim_rhs : Tendsto
        (fun h : ℝ => (g h / h) * (1 + g x ^ 2) / (1 - g x * g h))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 + g x ^ 2)) := by
      have h := hnum_lim.div hden_lim (by norm_num : (1 : ℝ) ≠ 0)
      simpa [Pi.div_def] using h
    have hcongr : (fun h : ℝ => h⁻¹ • (g (x + h) - g x)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun h : ℝ => (g h / h) * (1 + g x ^ 2) / (1 - g x * g h) := by
      filter_upwards [self_mem_nhdsWithin, hxI_ev, h0I_ev] with h hhne hxIh hIh
      have hh0 : h ≠ 0 := hhne
      have hfe := hFE x hx h hIh hxIh
      have hden : 1 - g x * g h ≠ 0 := hfe.1
      rw [smul_eq_mul, hfe.2]
      field_simp [hh0, hden]
      ring
    have hslope : Tendsto (fun h : ℝ => h⁻¹ • (g (x + h) - g x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 + g x ^ 2)) :=
      hlim_rhs.congr' hcongr.symm
    exact hasDerivAt_iff_tendsto_slope_zero.mpr hslope
  let H : ℝ → ℝ := fun y => Real.arctan (g y) - y
  have hH_deriv : ∀ x ∈ I, HasDerivAt H 0 x := by
    intro x hx
    have ha : HasDerivAt (fun y : ℝ => Real.arctan (g y))
        ((1 / (1 + (g x) ^ 2)) * (1 + g x ^ 2)) x :=
      (Real.hasDerivAt_arctan (g x)).comp x (hg_deriv x hx)
    have hsub := ha.sub (hasDerivAt_id x)
    have hzero : (1 / (1 + (g x) ^ 2)) * (1 + g x ^ 2) - 1 = 0 := by
      have hpos : 1 + (g x) ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    convert hsub using 1
    · ext y
      rfl
    · exact hzero.symm
  have hH_diff : DifferentiableOn ℝ H I := fun x hx =>
    (hH_deriv x hx).differentiableAt.differentiableWithinAt
  have hH_zero : I.EqOn (deriv H) 0 := fun x hx => (hH_deriv x hx).deriv
  intro x hx
  have hconst := hIopen.is_const_of_deriv_eq_zero hconv.isPreconnected hH_diff hH_zero h0 hx
  have harctan : Real.arctan (g x) = x := by
    have h := hconst
    simp only [H, hg0] at h
    simp [Real.arctan_zero] at h
    linarith
  have htan := congrArg Real.tan harctan
  simpa [Real.tan_arctan] using htan

end

end awesome_exams.ma117.final.y2019_fall.p12
