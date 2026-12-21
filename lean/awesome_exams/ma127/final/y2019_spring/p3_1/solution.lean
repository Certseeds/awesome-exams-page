module

public import awesome_exams.ma127.final.y2019_spring.p3_1.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p3_1

open Filter
open scoped Topology

public section

private lemma f3_1_eq_of_ne_zero {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    f3_1 x y = 1 / (Real.sqrt (x ^ 2 + y ^ 2 + 1) + 1) := by
  unfold f3_1
  have hsq : Real.sqrt (x ^ 2 + y ^ 2 + 1) ^ 2 = x ^ 2 + y ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hden : Real.sqrt (x ^ 2 + y ^ 2 + 1) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hxy]
  field_simp [hden]
  have hprod : (Real.sqrt (x ^ 2 + y ^ 2 + 1) - 1) *
      (Real.sqrt (x ^ 2 + y ^ 2 + 1) + 1) =
        Real.sqrt (x ^ 2 + y ^ 2 + 1) ^ 2 - 1 := by ring
  rw [hprod, hsq]
  ring

theorem p3_1 : p3_1_stmt := by
  unfold p3_1_stmt
  let g : ℝ × ℝ → ℝ := fun p => 1 / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) + 1)
  have hcont : Continuous g := by
    dsimp [g]
    have hd : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) + 1) := by
      fun_prop
    exact continuous_const.div hd (by intro p; positivity)
  have hlim : Tendsto g (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (1 / 2 : ℝ)) := by
    have h := hcont.tendsto ((0 : ℝ), (0 : ℝ))
    convert h using 1
    dsimp [g]
    norm_num
  have hlim' : Tendsto g (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (1 / 2 : ℝ)) :=
    hlim.mono_left nhdsWithin_le_nhds
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hxy : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h0
    have hpair : p.1 = 0 ∧ p.2 = 0 := sq_add_sq_eq_zero.mp h0
    apply hp
    exact Prod.ext hpair.1 hpair.2
  exact (f3_1_eq_of_ne_zero hxy).symm

end

end awesome_exams.ma127.final.y2019_spring.p3_1
