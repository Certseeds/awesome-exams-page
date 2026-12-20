module

public import awesome_exams.ma117.final.y2015_fall.p1_5.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p1_5

public section

private lemma deriv_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    simpa using (hasDerivAt_id x).const_mul (-1)
  have hcomp := (Real.hasDerivAt_exp (-x)).comp x hneg
  change HasDerivAt (fun y : ℝ => Real.exp (-y)) _ x at hcomp
  exact hcomp.congr_deriv (by ring)

private lemma deriv_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private lemma curve15_hasDerivAt (x : ℝ) :
    HasDerivAt curve15 ((2 * x - x ^ 2) * Real.exp (-x)) x := by
  have hprod := (deriv_sq x).mul (deriv_exp_neg x)
  change HasDerivAt curve15 _ x at hprod
  exact hprod.congr_deriv (by ring)

private lemma deriv_curve15_eq :
    deriv curve15 = fun x : ℝ => (2 * x - x ^ 2) * Real.exp (-x) := by
  funext x
  exact (curve15_hasDerivAt x).deriv

private lemma deriv_deriv_curve15_eq :
    deriv (deriv curve15) = fun x : ℝ => (x ^ 2 - 4 * x + 2) * Real.exp (-x) := by
  rw [deriv_curve15_eq]
  funext x
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hp : HasDerivAt (fun y : ℝ => 2 * y - y ^ 2) (2 - 2 * x) x := by
    have h := hlin.sub (deriv_sq x)
    convert h using 1
  have hprod := hp.mul (deriv_exp_neg x)
  change HasDerivAt (fun y : ℝ => (2 * y - y ^ 2) * Real.exp (-y)) _ x at hprod
  rw [hprod.deriv]
  ring

theorem p1_5 : p1_5_stmt := by
  have hderiv_pos : ∀ x ∈ Set.Ioo (1 : ℝ) 2, 0 < deriv curve15 x := by
    intro x hx
    rw [deriv_curve15_eq]
    have hpos : 0 < 2 * x - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_pos hpos (Real.exp_pos _)
  have hderiv_neg : ∀ x ∈ Set.Ioo (1 : ℝ) 2, deriv (deriv curve15) x < 0 := by
    intro x hx
    rw [deriv_deriv_curve15_eq]
    have hneg : x ^ 2 - 4 * x + 2 < 0 := by
      have hpos : 0 < (x - 1) * (3 - x) :=
        mul_pos (by linarith [hx.1]) (by linarith [hx.2])
      nlinarith
    exact mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
  have hcont : Continuous curve15 := by
    unfold curve15
    fun_prop
  refine ⟨fun x hx => ⟨hderiv_pos x hx, hderiv_neg x hx⟩, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioo (1 : ℝ) 2)
    · exact hcont.continuousOn
    · intro x hx
      rw [interior_Ioo] at hx
      exact hderiv_pos x hx
  · apply strictConcaveOn_of_deriv2_neg (convex_Ioo (1 : ℝ) 2) hcont.continuousOn
    intro x hx
    rw [interior_Ioo] at hx
    exact hderiv_neg x hx

end

end awesome_exams.ma117.final.y2015_fall.p1_5
