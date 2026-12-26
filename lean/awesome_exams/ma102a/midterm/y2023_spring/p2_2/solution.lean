module

public import awesome_exams.ma102a.midterm.y2023_spring.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p2_2

open Filter
open scoped Topology

@[expose] public section

private lemma deriv_aux (g : ℝ → ℝ) (y₀ : ℝ)
    (hF : ∀ᶠ x in 𝓝 (1 : ℝ), x ^ 3 - 7 * x * g x + g x ^ 3 + 5 = 0)
    (hg1 : g 1 = y₀) (hd : DifferentiableAt ℝ g 1) :
    3 - 7 * (y₀ + deriv g 1) + 3 * y₀ ^ 2 * deriv g 1 = 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
  have hzero : HasDerivAt (fun x : ℝ => x ^ 3 - 7 * x * g x + g x ^ 3 + 5) 0 1 :=
    hconst.congr_of_eventuallyEq hF
  have hdirect : HasDerivAt (fun x : ℝ => x ^ 3 - 7 * x * g x + g x ^ 3 + 5)
      (3 * (1 : ℝ) ^ 2 - 7 * (g 1 + 1 * deriv g 1) + 3 * g 1 ^ 2 * deriv g 1) 1 := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (1 : ℝ) ^ 2) 1 := hasDerivAt_pow 3 1
    have h2a : HasDerivAt (fun x : ℝ => 7 * x) 7 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 7
    have h2 : HasDerivAt (fun x : ℝ => 7 * x * g x) (7 * g 1 + 7 * 1 * deriv g 1) 1 :=
      h2a.mul hd.hasDerivAt
    have h3 : HasDerivAt (fun x : ℝ => g x ^ 3) (3 * g 1 ^ 2 * deriv g 1) 1 :=
      hd.hasDerivAt.pow 3
    convert (((h1.sub h2).add h3).add_const 5) using 1
    ring
  have heq := hzero.unique hdirect
  rw [hg1] at heq
  linarith

set_option linter.dupNamespace false in
theorem p2_2 : p2_2_stmt := by
  constructor
  · intro g hF hg1 hd
    have h := deriv_aux g 1 hF hg1 hd
    have hderiv : deriv g 1 = -1 := by linarith
    exact hd.hasDerivAt.congr_deriv hderiv
  · intro g hF hg1 hd
    have h := deriv_aux g 2 hF hg1 hd
    have hderiv : deriv g 1 = 11 / 5 := by linarith
    exact hd.hasDerivAt.congr_deriv hderiv

end

end awesome_exams.ma102a.midterm.y2023_spring.p2_2
