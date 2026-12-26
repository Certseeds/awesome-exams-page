module

public import awesome_exams.ma117.midterm.y2020_fall.p2_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_4

public section

theorem p2_4 : p2_4_stmt := by
  intro x y z t₀ zp hx hy hz hx0 hy0 hz0 hcon
  let H : ℝ → ℝ := fun t => x t ^ 2 + y t ^ 2 + z t ^ 2
  have hx2 : HasDerivAt (fun t : ℝ => x t ^ 2) (2 * x t₀ * 4) t₀ := by
    have h := hx.fun_pow 2
    simpa using h
  have hy2 : HasDerivAt (fun t : ℝ => y t ^ 2) (2 * y t₀ * 3) t₀ := by
    have h := hy.fun_pow 2
    simpa using h
  have hz2 : HasDerivAt (fun t : ℝ => z t ^ 2) (2 * z t₀ * zp) t₀ := by
    have h := hz.fun_pow 2
    simpa using h
  have hH : HasDerivAt H (2 * x t₀ * 4 + 2 * y t₀ * 3 + 2 * z t₀ * zp) t₀ := by
    have h := (hx2.add hy2).add hz2
    convert h using 1
  have hHconst : HasDerivAt H 0 t₀ := by
    have heq : H = fun _ : ℝ => (13 : ℝ) ^ 2 := by
      funext t
      exact hcon t
    rw [heq]
    exact hasDerivAt_const t₀ _
  have huniq := hH.unique hHconst
  rw [hx0, hy0, hz0] at huniq
  linarith

end

end awesome_exams.ma117.midterm.y2020_fall.p2_4
