module

public import awesome_exams.ma103.midterm.y2022_fall.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro m n A h
  by_contra hc
  push Not at hc
  have hker : A.mulVecLin.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hc x hx0 hx
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrank : Module.finrank ℝ ↥A.mulVecLin.range = Matrix.rank A := rfl
  have hrn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hrank, hrn] at hr
  rw [hker] at hr
  simp at hr
  omega

end

end awesome_exams.ma103.midterm.y2022_fall.p1_1
