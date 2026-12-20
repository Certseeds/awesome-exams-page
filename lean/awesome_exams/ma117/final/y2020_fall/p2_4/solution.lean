module

public import awesome_exams.ma117.final.y2020_fall.p2_4.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p2_4

public section

theorem p2_4 : p2_4_stmt := by
  intro x hx
  have hcos_pos : 0 < Real.cos x := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
  have hbase : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hexp : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have hpow : HasDerivAt (fun y : ℝ => (Real.cos y) ^ y)
      ((-Real.sin x) * x * (Real.cos x) ^ (x - 1) +
        1 * (Real.cos x) ^ x * Real.log (Real.cos x)) x :=
    hbase.rpow hexp hcos_pos
  have hfun_eq : f2_4 = fun y : ℝ => (Real.cos y) ^ y := by
    funext y
    unfold f2_4
    exact Real.rpow_eq_pow (Real.cos y) y
  have hderiv : deriv f2_4 x =
      (-Real.sin x) * x * (Real.cos x) ^ (x - 1) +
        1 * (Real.cos x) ^ x * Real.log (Real.cos x) := by
    rw [hfun_eq]
    simpa using hpow.deriv
  rw [hderiv]
  unfold f2_4
  rw [Real.rpow_eq_pow]
  rw [Real.rpow_sub hcos_pos x 1]
  have hpow1 : (Real.cos x) ^ (1 : ℝ) = Real.cos x := Real.rpow_one (Real.cos x)
  rw [hpow1, Real.tan_eq_sin_div_cos]
  field_simp [hcos_pos.ne']
  ring

end

end awesome_exams.ma117.final.y2020_fall.p2_4
