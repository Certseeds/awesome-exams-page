module

public import awesome_exams.ma117.final.y2022_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p2_2

public section

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt
  have hfderiv : ∀ k ∈ Finset.range 10,
      HasDerivAt (fun x : ℝ => 1 + ((k : ℝ) + 1) * x) ((k : ℝ) + 1) 0 := by
    intro k hk
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul ((k : ℝ) + 1)).const_add 1
    simpa using h
  have hprod := HasDerivAt.finsetProd
    (u := Finset.range 10)
    (f := fun k => fun x : ℝ => 1 + ((k : ℝ) + 1) * x)
    (f' := fun k => (k : ℝ) + 1) hfderiv
  have hf : f2_2 = (∏ k ∈ Finset.range 10, fun x : ℝ => 1 + ((k : ℝ) + 1) * x) := by
    funext x
    simp [f2_2, Finset.prod_apply]
  rw [hf, hprod.deriv]
  simp only [mul_zero, add_zero, Finset.prod_const_one, smul_eq_mul]
  norm_num

end

end awesome_exams.ma117.final.y2022_fall.p2_2
