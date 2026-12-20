module

public import awesome_exams.ma117.final.y2020_fall.p2_2.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p2_2

open Filter
open scoped Topology

public section

theorem p2_2 : p2_2_stmt := by
  intro f hf0 _hf1 hdf0 hddf0 _hdf1 _hddf1
  -- Differentiability of `f` near `log 1 = 0`.
  have hlog_tendsto : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto
  have hlog0 : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.log_one] using hlog_tendsto
  have hf_near_log : ∀ᶠ x in 𝓝 (1 : ℝ), DifferentiableAt ℝ f (Real.log x) :=
    hlog0.eventually hf0.1
  let H : ℝ → ℝ := fun x => deriv f (Real.log x) * x⁻¹
  have hEq : deriv (g2_2 f) =ᶠ[𝓝 (1 : ℝ)] H := by
    filter_upwards [hf_near_log, eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with x hfx hxne
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
    have hf : HasDerivAt f (deriv f (Real.log x)) (Real.log x) := hfx.hasDerivAt
    have hcomp : HasDerivAt (fun y : ℝ => f (Real.log y))
        (deriv f (Real.log x) * x⁻¹) x := by
      have h := hf.comp x hlog
      convert h using 1
      ext y; rfl
    have hderiv : deriv (g2_2 f) x = deriv f (Real.log x) * x⁻¹ := by
      have hfun : g2_2 f = fun y : ℝ => f (Real.log y) := by
        funext y
        unfold g2_2
        rfl
      rw [hfun]
      exact hcomp.deriv
    simpa [H] using hderiv
  rw [Filter.EventuallyEq.deriv_eq hEq]
  -- Compute derivative of `H` at `1`.
  have hlog1 : HasDerivAt Real.log 1⁻¹ (1 : ℝ) := Real.hasDerivAt_log one_ne_zero
  have hc0 : HasDerivAt (deriv f) (deriv (deriv f) 0) (Real.log 1) := by
    rw [Real.log_one]
    exact hf0.2.hasDerivAt
  have hC : HasDerivAt (fun x : ℝ => deriv f (Real.log x))
      ((deriv (deriv f) 0) * 1⁻¹) (1 : ℝ) := by
    have h := hc0.comp 1 hlog1
    convert h using 1
    ext y; rfl
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-((1 : ℝ) ^ 2)⁻¹) (1 : ℝ) :=
    hasDerivAt_inv (by norm_num)
  have hH : HasDerivAt H
      (((deriv (deriv f) 0) * 1⁻¹) * 1⁻¹ +
        (deriv f (Real.log 1)) * (-((1 : ℝ) ^ 2)⁻¹)) (1 : ℝ) := by
    have h := hC.fun_mul hinv
    simpa [H] using h
  have hH2 : deriv H 1 = 2 := by
    rw [hH.deriv]
    rw [Real.log_one, hdf0, hddf0]
    norm_num
  exact hH2

end

end awesome_exams.ma117.final.y2020_fall.p2_2
