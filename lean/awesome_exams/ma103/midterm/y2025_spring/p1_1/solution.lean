module

public import awesome_exams.ma103.midterm.y2025_spring.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_1

open scoped Matrix

public section

theorem p1_1 : p1_1_stmt := by
  intro A hA
  have hg : Function.Injective (matP.mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matP] at h0 h1 h2
    funext i
    fin_cases i <;> simp_all
  have hrange :
      Module.finrank ℝ ↥((matP.mulVecLin) ∘ₗ A.mulVecLin).range =
        Module.finrank ℝ ↥A.mulVecLin.range := by
    have h := LinearMap.finrank_range_of_inj
      (f := (matP.mulVecLin).domRestrict A.mulVecLin.range)
      (by
        intro a b hab
        exact Subtype.ext (hg hab))
    have heq : ((matP.mulVecLin).domRestrict A.mulVecLin.range).range =
        (matP.mulVecLin ∘ₗ A.mulVecLin).range := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨x, hx⟩ := z.2
        exact ⟨x, by rw [hx]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨⟨A.mulVecLin x, LinearMap.mem_range_self A.mulVecLin x⟩, rfl⟩
    rw [← heq]
    exact h
  change Module.finrank ℝ ↥(matP * A).mulVecLin.range = 2
  rw [Matrix.mulVecLin_mul, hrange]
  exact hA

end

end awesome_exams.ma103.midterm.y2025_spring.p1_1
