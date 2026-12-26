module

public import awesome_exams.ma117.midterm.y2020_fall.p2_3.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_3

open Filter Topology

public section

theorem p2_3 : p2_3_stmt := by
  intro f hf hf1 x hx
  let F : ℝ → ℝ := fun x => x ^ 3 / 3 + 2 * x - 1 / x - 1 / 3
  have hFderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((y + 1 / y) ^ 2) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (show (0 : ℝ) < y from hy)
    have hA : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (y ^ 2) y := by
      have h := (hasDerivAt_pow 3 y).div_const (3 : ℝ)
      convert h using 1
      norm_num
    have hB : HasDerivAt (fun x : ℝ => 2 * x) 2 y := by
      have h := hasDerivAt_const_mul (x := y) (c := (2 : ℝ))
      simpa using h
    have hC : HasDerivAt (fun x : ℝ => 1 / x) (-(y ^ 2)⁻¹) y := by
      have h := hasDerivAt_inv (x := y) hy0
      simpa [one_div] using h
    have hD : HasDerivAt (fun _ : ℝ => (1 / 3 : ℝ)) 0 y := hasDerivAt_const y (1 / 3 : ℝ)
    have h := (((hA.add hB).sub hC).sub hD)
    convert h using 1
    field_simp [hy0]
    ring
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) := by
    intro y hy
    exact (hf y hy).differentiableAt.differentiableWithinAt
  have hdiff_F : DifferentiableOn ℝ F (Set.Ioi (0 : ℝ)) := by
    intro y hy
    exact (hFderiv y hy).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv f) (deriv F) (Set.Ioi (0 : ℝ)) := by
    intro y hy
    rw [(hf y hy).deriv, (hFderiv y hy).deriv]
  have h1mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hEq := (isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi hdiff_f hdiff_F hderiv_eq h1mem ?_)
  · simpa [F] using hEq hx
  · simp [F, hf1]
    norm_num

end

end awesome_exams.ma117.midterm.y2020_fall.p2_3
