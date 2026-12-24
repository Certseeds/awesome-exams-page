module

public import awesome_exams.ma212.final.y2023_spring.p1_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p1_3

open MeasureTheory ProbabilityTheory

public section

theorem p1_3 : p1_3_stmt := by
  intro Ω _ P _ X Y μX μY σX σY ρ a b hX hY _hGauss hσX hσY _hμX _hμY hvarX hvarY hcorr
  have hcov : covariance X Y P = ρ * σX * σY := by
    unfold corr13 at hcorr
    rw [hvarX, hvarY, Real.sqrt_sq (le_of_lt hσX), Real.sqrt_sq (le_of_lt hσY)] at hcorr
    have hden : σX * σY ≠ 0 := mul_ne_zero hσX.ne' hσY.ne'
    field_simp [hden] at hcorr
    rw [hcorr]
    ring
  have hAX : MemLp (fun ω : Ω => a * X ω) 2 P := hX.const_mul a
  have hBY : MemLp (fun ω : Ω => b * Y ω) 2 P := hY.const_mul b
  have hsub := variance_fun_sub (μ := P) hAX hBY
  rw [variance_const_mul, variance_const_mul, hvarX, hvarY] at hsub
  have hcovmul : cov[fun ω : Ω => a * X ω, fun ω : Ω => b * Y ω; P] =
      a * b * cov[X, Y; P] := by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hcovmul, hcov] at hsub
  rw [hsub]
  ring

end

end awesome_exams.ma212.final.y2023_spring.p1_3
