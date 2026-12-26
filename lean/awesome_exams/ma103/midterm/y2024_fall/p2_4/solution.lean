module

public import awesome_exams.ma103.midterm.y2024_fall.p2_4.statement
import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_4

open scoped Matrix

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  intro A hker
  have hnullA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hnullAT := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  have hrankT : Module.finrank ℝ ↥A.transpose.mulVecLin.range =
      Module.finrank ℝ ↥A.mulVecLin.range := Matrix.rank_transpose A
  simp at hnullA hnullAT
  omega

end

end awesome_exams.ma103.midterm.y2024_fall.p2_4
