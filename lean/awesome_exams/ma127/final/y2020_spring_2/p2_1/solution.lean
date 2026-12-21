module

public import awesome_exams.ma127.final.y2020_spring_2.p2_1.statement

import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_1

public section

private lemma dotVec_self_nonneg (v : Vec3) : 0 ≤ dotVec v v := by
  have h : dotVec v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    unfold dotVec
    ring
  rw [h]
  positivity

private lemma lagrange_identity (u v : Vec3) :
    dotVec (crossVec u v) (crossVec u v) =
      dotVec u u * dotVec v v - (dotVec u v) ^ 2 := by
  simp [dotVec, crossVec]
  ring

theorem p2_1 : p2_1_stmt := by
  intro u v hu hv hdot
  have hu_nonneg := dotVec_self_nonneg u
  have hv_nonneg := dotVec_self_nonneg v
  have hu2 : dotVec u u = 4 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hu
    rw [normVec] at h
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    rw [Real.sq_sqrt hu_nonneg] at h
    exact h
  have hv2 : dotVec v v = 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hv
    rw [normVec] at h
    rw [Real.sq_sqrt hv_nonneg] at h
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  rw [normVec, lagrange_identity, hu2, hv2, hdot]
  norm_num

end

end awesome_exams.ma127.final.y2020_spring_2.p2_1
