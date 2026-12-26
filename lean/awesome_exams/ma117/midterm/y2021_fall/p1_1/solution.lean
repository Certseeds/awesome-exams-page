module

public import awesome_exams.ma117.midterm.y2021_fall.p1_1.statement
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_1

open Filter Topology

public section

/-- The cubic `x ^ 3 - 12 * x + 19` is strictly positive on `[-2, ∞)`. -/
private lemma cubic_pos_of_ge_neg_two (x : ℝ) (hx : -2 ≤ x) :
    0 < x ^ 3 - 12 * x + 19 := by
  have hfac : x ^ 3 - 12 * x + 19 = 3 + (x - 2) ^ 2 * (x + 4) := by ring
  rw [hfac]
  have hx4 : 0 < x + 4 := by linarith
  have hsq : 0 ≤ (x - 2) ^ 2 := sq_nonneg _
  linarith [mul_nonneg hsq (le_of_lt hx4)]

/-- The cubic `x ^ 3 - 12 * x + 19` is strictly increasing on `(-∞, -2]`. -/
private lemma cubic_strictMonoOn :
    StrictMonoOn (fun x : ℝ => x ^ 3 - 12 * x + 19) (Set.Iic (-2)) := by
  intro x hx y hy hxy
  have hx_le : x ≤ -2 := Set.mem_Iic.mp hx
  have hy_le : y ≤ -2 := Set.mem_Iic.mp hy
  have hxlt : x < -2 := lt_of_lt_of_le hxy hy_le
  have hpos : 0 < y ^ 2 + x * y + x ^ 2 - 12 := by
    have hx2 : 4 < x ^ 2 := by
      have h := mul_pos_of_neg_of_neg (show x + 2 < 0 by linarith)
        (show x - 2 < 0 by linarith)
      nlinarith
    have hy2 : 4 ≤ y ^ 2 := by
      have h := mul_nonneg_of_nonpos_of_nonpos (show y - 2 ≤ 0 by linarith)
        (show y + 2 ≤ 0 by linarith)
      nlinarith
    have hxy4 : 4 < x * y := by
      have h := mul_pos_of_neg_of_neg (show y < 0 by linarith)
        (show x - y < 0 by linarith)
      nlinarith
    nlinarith
  rw [← sub_pos]
  have hdiff : (y ^ 3 - 12 * y + 19) - (x ^ 3 - 12 * x + 19)
      = (y - x) * (y ^ 2 + x * y + x ^ 2 - 12) := by ring
  rw [hdiff]
  exact mul_pos (sub_pos.mpr hxy) hpos

theorem p1_1 : p1_1_stmt := by
  -- existence of a root in `[-5, -4]` by IVT
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 12 * x + 19) (Set.Icc (-5) (-4)) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 12 * x + 19) (-5))
      ((fun x : ℝ => x ^ 3 - 12 * x + 19) (-4)) := by
    constructor <;> norm_num
  obtain ⟨c, _, hc0⟩ :=
    intermediate_value_Icc (by norm_num : (-5 : ℝ) ≤ -4) hcont hmem
  have hc0' : c ^ 3 - 12 * c + 19 = 0 := by simpa using hc0
  refine ⟨c, hc0', ?_⟩
  intro y hy
  have hy_lt : y < -2 := by
    by_contra h
    exact (ne_of_gt (cubic_pos_of_ge_neg_two y (le_of_not_gt h))) hy
  have hc_lt : c < -2 := by
    by_contra h
    exact (ne_of_gt (cubic_pos_of_ge_neg_two c (le_of_not_gt h))) hc0'
  exact cubic_strictMonoOn.injOn (Set.mem_Iic.mpr (le_of_lt hy_lt))
    (Set.mem_Iic.mpr (le_of_lt hc_lt)) (by rw [hy, hc0'])

end

end awesome_exams.ma117.midterm.y2021_fall.p1_1
