module

public import awesome_exams.ma103.midterm.y2024_spring.p1_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  intro m n A hA x hx
  have hrn : Module.finrank ℝ (LinearMap.range A.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Module.finrank ℝ (Fin n → ℝ) :=
    LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = n := hA
  have hk0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hkbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk0
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hkbot
  apply hinj
  simpa using hx

end

end awesome_exams.ma103.midterm.y2024_spring.p1_2
