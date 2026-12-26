module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_2.statement

import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_2

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p2_2 : p2_2_stmt := by
  intro A hker
  have hA := (Matrix.mulVecLin A).finrank_range_add_finrank_ker
  have hAt := (Matrix.mulVecLin Aᵀ).finrank_range_add_finrank_ker
  rw [hker, Module.finrank_fin_fun] at hA
  rw [Module.finrank_fin_fun] at hAt
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Aᵀ)) =
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) := Matrix.rank_transpose A
  omega

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_2
