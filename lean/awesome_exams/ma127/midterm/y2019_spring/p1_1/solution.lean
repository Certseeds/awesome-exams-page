module

public import awesome_exams.ma127.midterm.y2019_spring.p1_1.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_1

open Filter
open scoped Topology

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro a hneg hsum
  have hzero : Tendsto a atTop (𝓝 (0 : ℝ)) := hsum.tendsto_atTop_zero
  have hsmall : ∀ᶠ n in atTop, |a n| < 1 :=
    hzero.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hbound : ∀ᶠ n in atTop, ‖(a n) ^ 2‖ ≤ -a n := by
    filter_upwards [hsmall, eventually_gt_atTop 1000] with n hn hgt
    have han : a n < 0 := hneg n hgt
    have hsquare : ‖(a n) ^ 2‖ = (a n) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a n))]
    rw [hsquare]
    have hb0 : 0 ≤ -a n := le_of_lt (neg_pos.mpr han)
    have hb1 : -a n ≤ 1 := by
      have : |a n| = -a n := abs_of_neg han
      linarith
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
  exact Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => -a n) hsum.neg hbound

end

end awesome_exams.ma127.midterm.y2019_spring.p1_1
