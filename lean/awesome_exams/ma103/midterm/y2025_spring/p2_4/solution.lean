module

public import awesome_exams.ma103.midterm.y2025_spring.p2_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_4

open scoped Matrix

public section

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  set w : Fin 4 → ℝ := ![-1, 1, 0, 0] with hwdef
  have hwne : w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [hwdef] at h0
  have hker : matA.mulVecLin.ker = ℝ ∙ w := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      have h2 := congrFun hx 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA] at h0 h1 h2
      rw [Submodule.mem_span_singleton]
      refine ⟨x 1, ?_⟩
      funext k
      fin_cases k <;> simp [hwdef] <;> linarith
    · apply Submodule.span_le.mpr
      intro x hx
      have hx' : x = w := Set.mem_singleton_iff.mp hx
      subst hx'
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext k
      fin_cases k <;> norm_num [hwdef, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hsum := LinearMap.finrank_range_add_finrank_ker matA.mulVecLin
  rw [hker, finrank_span_singleton hwne, Module.finrank_fin_fun] at hsum
  change Module.finrank ℝ ↥matA.mulVecLin.range = 3
  norm_num at hsum ⊢
  omega

end

end awesome_exams.ma103.midterm.y2025_spring.p2_4
