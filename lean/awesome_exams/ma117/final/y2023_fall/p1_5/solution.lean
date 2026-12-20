module

public import awesome_exams.ma117.final.y2023_fall.p1_5.statement
import Mathlib.Analysis.Calculus.DerivativeTest

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p1_5

public section

theorem p1_5 : p1_5_stmt := by
  intro f x₀ c hx0 hfdiff hsecond heq hderiv0
  have hx0c : x₀ * c = Real.exp (-x₀) - 1 := by
    have h := heq
    rw [hderiv0] at h
    ring_nf at h
    linarith
  have hc_eq : c = (Real.exp (-x₀) - 1) / x₀ := by
    rw [eq_div_iff hx0]
    simpa [mul_comm] using hx0c
  have hc_neg : c < 0 := by
    rw [hc_eq]
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · apply div_neg_of_pos_of_neg
      · have h1 : (0 : ℝ) < -x₀ := by linarith
        have h2 : (1 : ℝ) < Real.exp (-x₀) := by
          simpa using Real.exp_lt_exp.mpr h1
        linarith
      · exact hneg
    · apply div_neg_of_neg_of_pos
      · have h1 : -x₀ < 0 := by linarith
        have h2 : Real.exp (-x₀) < 1 := by
          simpa using Real.exp_lt_exp.mpr h1
        linarith
      · exact hpos
  have hcont : ContinuousAt f x₀ := (hfdiff.self_of_nhds).continuousAt
  have hdd : deriv (deriv f) x₀ < 0 := by
    rw [hsecond.deriv]
    exact hc_neg
  exact isLocalMax_of_deriv_deriv_neg hdd hderiv0 hcont

end

end awesome_exams.ma117.final.y2023_fall.p1_5
