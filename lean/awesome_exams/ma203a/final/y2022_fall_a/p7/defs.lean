module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p7

@[expose] public section

/-- 题面给定的积分系数 $a_n = \int_0^{\pi} \sqrt{x}\cos(nx)\,dx$（未除以 $\pi$ 的傅里叶余弦积分）。 -/
noncomputable def a (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, Real.sqrt x * Real.cos (n * x)

end

end awesome_exams.ma203a.final.y2022_fall_a.p7
