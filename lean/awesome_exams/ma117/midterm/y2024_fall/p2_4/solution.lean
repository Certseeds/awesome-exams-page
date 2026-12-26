module

public import awesome_exams.ma117.midterm.y2024_fall.p2_4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_4

open Filter Topology

public section

theorem p2_4 : p2_4_stmt := by
  intro f fp hf hid
  have hf0 : f 0 = 1 := by
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simpa using hid 0 h0mem
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (f x))
      (Real.cos (f 0) * fp) 0 := by
    have h := (Real.hasDerivAt_sin (f 0)).comp 0 hf
    simpa [Function.comp_def] using h
  have hmul : HasDerivAt (fun x : ℝ => x * Real.sin (f x))
      (1 * Real.sin (f 0) + 0 * (Real.cos (f 0) * fp)) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).mul hsin using 1
    · funext x
      simp
    · simp
  have hL : HasDerivAt (fun x : ℝ => f x + x * Real.sin (f x))
      (fp + (1 * Real.sin (f 0) + 0 * (Real.cos (f 0) * fp))) 0 := by
    convert hf.add hmul using 1
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (0 : ℝ) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hR : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (0 : ℝ) 0 := by
    simpa using h2.add_const (1 : ℝ)
  have hev : (fun x : ℝ => f x + x * Real.sin (f x))
      =ᶠ[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2 + 1) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hid x hx
  have hL0 : HasDerivAt (fun x : ℝ => f x + x * Real.sin (f x)) 0 0 :=
    hR.congr_of_eventuallyEq hev
  have hderiv_eq : fp + (1 * Real.sin (f 0) + 0 * (Real.cos (f 0) * fp)) = 0 :=
    hL.unique hL0
  have hderiv_eq' : fp + Real.sin 1 = 0 := by
    simpa [hf0] using hderiv_eq
  linarith

end

end awesome_exams.ma117.midterm.y2024_fall.p2_4
