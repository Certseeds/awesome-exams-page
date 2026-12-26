module

public import awesome_exams.ma117.midterm.y2024_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_2

public section

theorem p2_2 : p2_2_stmt := by
  have h0 : f22 0 = 1 := by
    unfold f22
    norm_num [Real.one_rpow]
  have hpoly : HasDerivAt (fun x : ℝ => 1 + 5 * x ^ 4) (0 : ℝ) 0 := by
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (0 : ℝ) 0 := by
      simpa using hasDerivAt_pow 4 (0 : ℝ)
    have h5 : HasDerivAt (fun x : ℝ => 5 * x ^ 4) (0 : ℝ) 0 := by
      simpa using h4.const_mul (5 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => (fun _ : ℝ => (1 : ℝ)) x + (fun x : ℝ => 5 * x ^ 4) x)
        (0 + 0 : ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add h5
    simpa [Pi.add_apply] using h1
  have hrpow := hpoly.rpow_const (p := (1 : ℝ) / 3)
    (Or.inl (by norm_num : (1 : ℝ) + 5 * (0 : ℝ) ^ 4 ≠ 0))
  have hhas : HasDerivAt f22 0 0 := by
    unfold f22
    simpa using hrpow
  have hderiv : deriv f22 0 = 0 := hhas.deriv
  refine ⟨h0, hhas, ?_⟩
  intro x
  rw [h0, hderiv]
  ring

end

end awesome_exams.ma117.midterm.y2024_fall.p2_2
