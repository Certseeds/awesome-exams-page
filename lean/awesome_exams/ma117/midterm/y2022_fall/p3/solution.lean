module

public import awesome_exams.ma117.midterm.y2022_fall.p3.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p3

open Filter Topology MeasureTheory

public section

private lemma continuous_cubic_like : Continuous (fun x : ℝ => x ^ 5 + 2 * x - 100) := by
  fun_prop

private lemma deriv_cubic_like_pos (x : ℝ) :
    0 < deriv (fun x : ℝ => x ^ 5 + 2 * x - 100) x := by
  have h : HasDerivAt (fun x : ℝ => x ^ 5 + 2 * x - 100) (5 * x ^ 4 + 2) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by
      simpa using hasDerivAt_pow 5 x
    have hm : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul 2
    simpa using (hp.add hm).sub_const 100
  rw [h.deriv]
  have hx4 : 0 ≤ x ^ 4 := by positivity
  linarith

theorem p3 : p3_stmt := by
  have hcont : Continuous (fun x : ℝ => x ^ 5 + 2 * x - 100) := continuous_cubic_like
  have hmem : (0 : ℝ) ∈ Set.Ioo ((2 : ℝ) ^ 5 + 2 * 2 - 100)
      ((3 : ℝ) ^ 5 + 2 * 3 - 100) := by norm_num
  have hivt := intermediate_value_Ioo (show (2 : ℝ) ≤ 3 by norm_num)
    (f := fun x : ℝ => x ^ 5 + 2 * x - 100) hcont.continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := hivt hmem
  have hmono : StrictMono (fun x : ℝ => x ^ 5 + 2 * x - 100) :=
    strictMono_of_deriv_pos (f := fun x : ℝ => x ^ 5 + 2 * x - 100)
      (fun x => deriv_cubic_like_pos x)
  refine ⟨x₀, hx₀_root, ?_⟩
  intro y hy
  exact hmono.injective (hy.trans hx₀_root.symm)

end

end awesome_exams.ma117.midterm.y2022_fall.p3
