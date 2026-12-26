module

public import awesome_exams.ma102a.midterm.y2023_spring.p1_1.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_1

public section

/-- 第 1-1 题：$z_x=y x^{y-1}+2xy\cos(x^2y)$，$z_y=x^{y}\ln x+x^{2}\cos(x^2y)$。 -/
theorem p1_1 : p1_1_stmt := by
  intro x y hx hy
  have hx0 : x ≠ 0 := ne_of_gt hx
  constructor
  · have hpow : HasDerivAt (fun u : ℝ => u ^ y) (1 * y * x ^ (y - 1)) x :=
      (hasDerivAt_id' x).rpow_const (Or.inl hx0)
    have hsin : HasDerivAt (fun u : ℝ => Real.sin (u ^ 2 * y))
        (Real.cos (x ^ 2 * y) * (2 * x ^ 1 * 1 * y)) x :=
      (((hasDerivAt_id' x).pow 2).mul_const y).sin
    convert hpow.add hsin using 1
    · rfl
    · simp only [pow_one]
      ring
  · have hpow : HasDerivAt (fun v : ℝ => x ^ v) (Real.log x * 1 * x ^ y) y :=
      (hasDerivAt_id' y).const_rpow hx
    have hsin : HasDerivAt (fun v : ℝ => Real.sin (x ^ 2 * v))
        (Real.cos (x ^ 2 * y) * (x ^ 2 * 1)) y :=
      ((hasDerivAt_id' y).const_mul (x ^ 2)).sin
    convert hpow.add hsin using 1
    · rfl
    · ring

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_1
