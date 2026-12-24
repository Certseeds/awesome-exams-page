module

public import awesome_exams.ma212.final.y2020_spring.p2_8.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p2_8

public section

open MeasureTheory ProbabilityTheory

theorem p2_8 : p2_8_stmt := by
  intro Ω _ μ _ X hX hmean hvar
  unfold squareAffine28
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have hX1 : Integrable X μ := hX.integrable (by norm_num)
  have hsq : ∫ ω, X ω ^ 2 ∂μ = 4 := by
    have h := variance_eq_sub hX
    rw [hmean] at h
    norm_num at h
    linarith
  have hcongr : (fun ω => (3 * X ω - 2) ^ 2) =
      fun ω => 9 * X ω ^ 2 + (-12) * X ω + 4 := by
    funext ω; ring
  rw [hcongr]
  have h9 : Integrable (fun ω => 9 * X ω ^ 2) μ := hX2.const_mul 9
  have hm12 : Integrable (fun ω => (-12) * X ω) μ := hX1.const_mul (-12)
  have hsum_int : Integrable (fun ω => 9 * X ω ^ 2 + (-12) * X ω) μ := h9.add hm12
  rw [integral_add hsum_int (integrable_const (4 : ℝ))]
  rw [integral_add h9 hm12]
  rw [integral_const_mul, integral_const_mul]
  simp [hsq, hmean]
  norm_num

end

end awesome_exams.ma212.final.y2020_spring.p2_8
