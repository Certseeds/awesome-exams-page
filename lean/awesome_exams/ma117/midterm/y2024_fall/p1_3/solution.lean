module

public import awesome_exams.ma117.midterm.y2024_fall.p1_3.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_3

public section

theorem p1_3 : p1_3_stmt := by
  intro f hcont hdiff hcont' hpos
  have hmono : StrictMonoOn (deriv f) (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcont' ?_
    intro x hx
    rw [interior_Icc] at hx
    exact hpos x hx
  have hff' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x := by
    intro x hx
    exact (hdiff x hx).hasDerivAt
  obtain ⟨c, hc, hceq⟩ :=
    exists_hasDerivAt_eq_slope f (deriv f) (by norm_num : (0 : ℝ) < 1) hcont hff'
  have hcI : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have hlt0 : deriv f 0 < deriv f c :=
    hmono (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hcI hc.1
  have hlt1 : deriv f c < deriv f 1 :=
    hmono hcI (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hc.2
  have hcval : deriv f c = f 1 - f 0 := by
    rw [hceq]
    norm_num
  constructor <;> linarith

end

end awesome_exams.ma117.midterm.y2024_fall.p1_3
