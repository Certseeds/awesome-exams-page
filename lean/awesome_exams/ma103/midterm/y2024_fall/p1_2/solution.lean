module

public import awesome_exams.ma103.midterm.y2024_fall.p1_2.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_2

open scoped Matrix

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  intro m n E A B hdet hEA
  have hEunit : IsUnit E.det := isUnit_iff_ne_zero.mpr hdet
  have hinj : Function.Injective E.mulVec := by
    intro u v huv
    have hu := congrArg (fun w => E⁻¹.mulVec w) huv
    change E⁻¹.mulVec (E.mulVec u) = E⁻¹.mulVec (E.mulVec v) at hu
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hEunit,
      Matrix.one_mulVec, Matrix.one_mulVec] at hu
    exact hu
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [← hEA, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx; rw [hx, Matrix.mulVec_zero]
  · intro hx
    exact hinj (hx.trans (Matrix.mulVec_zero E).symm)

end

end awesome_exams.ma103.midterm.y2024_fall.p1_2
