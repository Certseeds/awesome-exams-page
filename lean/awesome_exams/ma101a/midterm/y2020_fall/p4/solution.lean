module

public import awesome_exams.ma101a.midterm.y2020_fall.p4.statement

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p4

public section

/-! ### 证明

令 `g x = f x * exp (-x)`。由 `f` 与 `exp` 处处可导，`g` 处处可导，且
`g' x = f' x * exp (-x) + f x * (-exp (-x)) = f x * exp (-x) - f x * exp (-x) = 0`。
于是由 `is_const_of_deriv_eq_zero`（ℝ 上导数为零的函数为常值）得 `g` 为常值，
取 `C = g 0`。最后在 `f x * exp (-x) = C` 两边乘以 `exp x`，并利用
`exp (-x) * exp x = exp 0 = 1` 得 `f x = C * exp x`。 -/

/-- 第 4 题：若 `f : ℝ → ℝ` 处处可导且 `f' = f`，则 `f x = C * exp x`。 -/
theorem p4 : p4_stmt := by
  intro f hf hderiv
  -- `g x = f x * exp (-x)` 是 `f x / exp x` 的另一种写法。
  let g : ℝ → ℝ := fun x => f x * Real.exp (-x)
  -- `g` 在任意点 `x` 处的导数：乘积法则 + 链式法则。
  have hg_at : ∀ x : ℝ,
      HasDerivAt g (deriv f x * Real.exp (-x) + f x * (Real.exp (-x) * (-1))) x := by
    intro x
    have hf_at : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := hasDerivAt_neg' x
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    exact hf_at.mul hexp
  -- 因而 `g` 处处可导，且 `g' x = 0`。
  have hg_diff : Differentiable ℝ g := fun x => (hg_at x).differentiableAt
  have hg_deriv : ∀ x : ℝ, deriv g x = 0 := by
    intro x
    rw [(hg_at x).deriv, hderiv x]
    ring
  -- 由导数为零得 `g` 为常值函数。
  have hconst : ∀ x y : ℝ, g x = g y :=
    is_const_of_deriv_eq_zero hg_diff hg_deriv
  -- 取 `C = g 0`。
  refine ⟨g 0, fun x => ?_⟩
  have hx : f x * Real.exp (-x) = g 0 := hconst x 0
  -- 两边乘以 `exp x`，并用 `exp (-x) * exp x = exp 0 = 1`。
  have h1 : f x * Real.exp (-x) * Real.exp x = g 0 * Real.exp x := by rw [hx]
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
  exact h1

end

end awesome_exams.ma101a.midterm.y2020_fall.p4
