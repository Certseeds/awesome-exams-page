module

public import awesome_exams.ma103.midterm.y2022_fall.p2_1.statement
import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_1

open scoped Matrix

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro A h
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  have hdom : Module.finrank ℝ (Fin 8 → ℝ) = 8 := Module.finrank_fin_fun ℝ
  rw [h, hdom] at h1
  have hr : A.rank = 5 := by
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) = 5
    omega
  have hrT : Aᵀ.rank = 5 := by rw [Matrix.rank_transpose, hr]
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Aᵀ)
  have hdomT : Module.finrank ℝ (Fin 5 → ℝ) = 5 := Module.finrank_fin_fun ℝ
  rw [hdomT] at h2
  have hrT' : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Aᵀ)) = 5 := hrT
  rw [hrT'] at h2
  omega

end

end awesome_exams.ma103.midterm.y2022_fall.p2_1
