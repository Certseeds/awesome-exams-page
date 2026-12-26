module

public import awesome_exams.ma103.midterm.y2025_spring.p1_5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_5

public section

theorem p1_5 : p1_5_stmt := by
  intro m n A b hinf
  by_contra hcon
  push Not at hcon
  have hle : Matrix.rank A ≤ n := by simpa using Matrix.rank_le_card_width A
  have hrank : Matrix.rank A = n := le_antisymm hle hcon
  have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hsum
  have hrfin : Module.finrank ℝ ↥A.mulVecLin.range = n := hrank
  rw [hrfin] at hsum
  have hkerfin : Module.finrank ℝ ↥A.mulVecLin.ker = 0 := by omega
  have hkerbot : A.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp hkerfin
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hkerbot
  have hsub : ({x : Fin n → ℝ | A.mulVec x = b}).Subsingleton := by
    intro x hx y hy
    apply hinj
    exact hx.trans hy.symm
  exact hinf hsub.finite

end

end awesome_exams.ma103.midterm.y2025_spring.p1_5
