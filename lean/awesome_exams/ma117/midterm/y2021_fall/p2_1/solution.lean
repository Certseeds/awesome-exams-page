module

public import awesome_exams.ma117.midterm.y2021_fall.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_1

open Filter Topology

public section

theorem p2_1 : p2_1_stmt := by
  intro g b h0 h2
  have hP : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => y ^ 3 + g * y ^ 2 + b * y + 1)
        (3 * x ^ 2 + 2 * g * x + b) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2' : HasDerivAt (fun y : ℝ => g * y ^ 2) (g * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul g
      simpa [mul_comm, mul_assoc] using this
    have h3 : HasDerivAt (fun y : ℝ => b * y) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have h4 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    convert (h1.add h2').add h3 |>.add h4 using 1
    ring
  have hQ : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => 3 * y ^ 2 + 2 * g * y + b)
        (6 * x + 2 * g) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
    have h2' : HasDerivAt (fun y : ℝ => 2 * g * y) (2 * g) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * g)
    have h3 : HasDerivAt (fun _ : ℝ => b) 0 x := hasDerivAt_const x b
    convert (h1.add h2').add h3 using 1
    ring
  have hPderiv : deriv (fun y : ℝ => y ^ 3 + g * y ^ 2 + b * y + 1)
      = fun x : ℝ => 3 * x ^ 2 + 2 * g * x + b := by
    funext x
    exact (hP x).deriv
  have hQderiv : deriv (fun y : ℝ => 3 * y ^ 2 + 2 * g * y + b)
      = fun x : ℝ => 6 * x + 2 * g := by
    funext x
    exact (hQ x).deriv
  rw [hPderiv, hQderiv] at h2
  have h2'' : 6 * (-1) + 2 * g = 0 := by simpa using h2
  have h0' : g - b = 0 := by
    have hval : (fun x : ℝ => x ^ 3 + g * x ^ 2 + b * x + 1) (-1) = g - b := by
      norm_num
      ring
    rw [hval] at h0
    exact h0
  linarith

end

end awesome_exams.ma117.midterm.y2021_fall.p2_1
