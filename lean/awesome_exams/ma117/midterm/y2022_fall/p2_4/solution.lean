module

public import awesome_exams.ma117.midterm.y2022_fall.p2_4.statement
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_4

open Filter Topology MeasureTheory

public section

theorem p2_4 : p2_4_stmt := by
  have hsin_div : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero
  have hcos : Tendsto (fun x : ℝ => Real.cos x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := Real.continuous_cos.continuousAt (x := (0 : ℝ)).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsin_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    have h := hsin_div.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
    filter_upwards [h, self_mem_nhdsWithin] with x hx hxne
    intro hs
    apply hx
    rw [hs, zero_div]
  have hcos_ev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Real.cos x ≠ 0 :=
    hcos.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun x : ℝ => x * Real.tan x / (1 - Real.cos x)) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun x => (x / Real.sin x) * ((1 + Real.cos x) / Real.cos x) := by
    filter_upwards [hsin_ev, hcos_ev] with x hsin_x hcos_x
    have h1mc : 1 - Real.cos x ≠ 0 := by
      intro h
      have hc : Real.cos x = 1 := by linarith
      have hsq : Real.sin x ^ 2 = 0 := by
        rw [Real.sin_sq, hc]
        norm_num
      exact hsin_x (sq_eq_zero_iff.mp hsq)
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin_x, hcos_x, h1mc]
    rw [Real.sin_sq]
    ring
  have hx_div_sin : Tendsto (fun x : ℝ => x / Real.sin x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := hsin_div.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [inv_div] using h
  have hcorr : Tendsto (fun x : ℝ => (1 + Real.cos x) / Real.cos x)
      (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      tendsto_const_nhds
    have h := (h1.add hcos).div hcos (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hprod := hx_div_sin.mul hcorr
  have hprod2 : Tendsto (fun x : ℝ => (x / Real.sin x) * ((1 + Real.cos x) / Real.cos x))
      (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    simpa using hprod
  exact Filter.Tendsto.congr' heq.symm hprod2

end

end awesome_exams.ma117.midterm.y2022_fall.p2_4
