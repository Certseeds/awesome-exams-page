module

public import awesome_exams.ma117.final.y2023_fall.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p5

public section

private lemma sq_div_two_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ 2 / 2) x x := by
  have h := (hasDerivAt_pow 2 x).div_const 2
  convert h using 1
  norm_num

private lemma neg_sq_div_two_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-x) x := by
  have h := (sq_div_two_hasDerivAt x).neg
  convert h using 1

private lemma exp_sq_div_two_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (z ^ 2 / 2))
      (Real.exp (x ^ 2 / 2) * x) x := by
  have h := (Real.hasDerivAt_exp (x ^ 2 / 2)).comp x (sq_div_two_hasDerivAt x)
  convert h using 1
  funext z
  rfl

private lemma exp_neg_sq_div_two_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
      (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
  have h := (Real.hasDerivAt_exp (-(x ^ 2 / 2))).comp x (neg_sq_div_two_hasDerivAt x)
  convert h using 1
  funext z
  rfl

private lemma sq_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  convert h using 1
  norm_num

private lemma sol5_hasDerivAt (x : ℝ) :
    HasDerivAt sol5 (x ^ 3 - x * sol5 x) x := by
  have hconst : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x 2
  have hfour : HasDerivAt (fun z : ℝ => 4 * Real.exp (-(z ^ 2 / 2)))
      (4 * (Real.exp (-(x ^ 2 / 2)) * (-x))) x :=
    (exp_neg_sq_div_two_hasDerivAt x).const_mul 4
  have h := (sq_hasDerivAt x).sub hconst |>.sub hfour
  convert h using 1
  · funext z; simp [sol5]
  · simp [sol5]
    ring

private lemma sol5_zero : sol5 0 = -6 := by
  unfold sol5
  norm_num

theorem p5 : p5_stmt := by
  refine ⟨sol5_hasDerivAt, sol5_zero, ?_⟩
  intro y hy hy0 x
  let e : ℝ → ℝ := fun z => Real.exp (z ^ 2 / 2)
  let h : ℝ → ℝ := fun z => (y z - sol5 z) * e z
  have he : ∀ z : ℝ, HasDerivAt e (e z * z) z := by
    intro z
    convert exp_sq_div_two_hasDerivAt z using 1
  have hder : ∀ z : ℝ, HasDerivAt h 0 z := by
    intro z
    have hd : HasDerivAt (fun w : ℝ => y w - sol5 w) (-z * (y z - sol5 z)) z := by
      have hsub := (hy z).sub (sol5_hasDerivAt z)
      convert hsub using 1
      ring
    have hprod := hd.mul (he z)
    convert hprod using 1
    ring
  have hdiff : Differentiable ℝ h := fun z => (hder z).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun z => (hder z).deriv) x 0
  have hh0 : h 0 = 0 := by
    have : y 0 - sol5 0 = 0 := by rw [hy0, sol5_zero]; norm_num
    simp [h, e, this]
  have hx0 : h x = 0 := by rw [hconst, hh0]
  have hne : e x ≠ 0 := (Real.exp_pos _).ne'
  have hmul : (y x - sol5 x) * e x = 0 := by simpa [h] using hx0
  have hzero : y x - sol5 x = 0 := (mul_eq_zero.mp hmul).resolve_right hne
  linarith

end

end awesome_exams.ma117.final.y2023_fall.p5
