module

public import awesome_exams.ma117.final.y2018_fall.p16.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p16

public section

private noncomputable def g (t : ℝ) : ℝ := (t - 2) ^ 2 / 2

private lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (x - 2) x := by
  unfold g
  have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 2
  have h2 := h1.pow 2
  have h3 := h2.div_const 2
  convert h3 using 1
  simp

private lemma rhs_eq (x y : ℝ) : rhs x y = (x - 2) * (y + 3) := by
  unfold rhs
  ring

private lemma z_hasDerivAt (y : ℝ → ℝ)
    (hy : ∀ x : ℝ, HasDerivAt y (rhs x (y x)) x) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (y t + 3) * Real.exp (-(g t))) 0 x := by
  have hg := hasDerivAt_g x
  have hneg0 := hg.neg
  have hneg : HasDerivAt (fun t : ℝ => -(g t)) (-(x - 2)) x := by
    convert hneg0 using 1
  have hexp0 := (Real.hasDerivAt_exp (-(g x))).comp x hneg
  have hexp_val : Real.exp (-(g x)) * (-(x - 2)) =
      -Real.exp (-(g x)) * (x - 2) := by ring
  rw [hexp_val] at hexp0
  have hfun_exp : (Real.exp ∘ fun t : ℝ => -(g t)) =
      fun t : ℝ => Real.exp (-(g t)) := by
    funext t
    rfl
  rw [hfun_exp] at hexp0
  have hyx0 : HasDerivAt (fun t : ℝ => y t + 3) (rhs x (y x)) x := by
    simpa using (hy x).add_const 3
  have hprod0 := hyx0.mul hexp0
  have hprod_fun : ((fun t : ℝ => y t + 3) * fun t : ℝ => Real.exp (-(g t))) =
      fun t : ℝ => (y t + 3) * Real.exp (-(g t)) := by
    funext t
    simp [Pi.mul_apply]
  rw [hprod_fun] at hprod0
  convert hprod0 using 1
  rw [rhs_eq]
  ring

private lemma forward (y : ℝ → ℝ)
    (hy : ∀ x : ℝ, HasDerivAt y (rhs x (y x)) x) :
    ∃ C : ℝ, ∀ x : ℝ, y x = -3 + C * Real.exp ((x - 2) ^ 2 / 2) := by
  let z : ℝ → ℝ := fun t => (y t + 3) * Real.exp (-(g t))
  have hz : ∀ x : ℝ, HasDerivAt z 0 x := fun x => z_hasDerivAt y hy x
  have hzdiff : Differentiable ℝ z := fun x => (hz x).differentiableAt
  have hzderiv : ∀ x : ℝ, deriv z x = 0 := fun x => (hz x).deriv
  refine ⟨z 0, fun x => ?_⟩
  have hconst := is_const_of_deriv_eq_zero hzdiff hzderiv x 0
  have hzx : z x = (y x + 3) * Real.exp (-(g x)) := rfl
  rw [hzx] at hconst
  have hmul := congrArg (fun t : ℝ => t * Real.exp (g x)) hconst
  have hleft : (y x + 3) * Real.exp (-(g x)) * Real.exp (g x) = y x + 3 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hleft] at hmul
  have hgx : g x = (x - 2) ^ 2 / 2 := rfl
  rw [hgx] at hmul
  linarith

private lemma backward (y : ℝ → ℝ)
    (h : ∃ C : ℝ, ∀ x : ℝ, y x = -3 + C * Real.exp ((x - 2) ^ 2 / 2)) :
    ∀ x : ℝ, HasDerivAt y (rhs x (y x)) x := by
  rcases h with ⟨C, hC⟩
  intro x
  have hg := hasDerivAt_g x
  have hexp0 := (Real.hasDerivAt_exp (g x)).comp x hg
  have hexp_val : Real.exp (g x) * (x - 2) =
      (x - 2) * Real.exp (g x) := by ring
  rw [hexp_val] at hexp0
  have hfun_exp : (Real.exp ∘ g) = fun t : ℝ => Real.exp (g t) := by
    funext t
    rfl
  rw [hfun_exp] at hexp0
  have hCexp := hexp0.const_mul C
  have hyder0 := hCexp.add_const (-3)
  have hyfun : (fun t : ℝ => C * Real.exp (g t) + -3) = y := by
    funext t
    rw [hC t]
    unfold g
    ring
  rw [hyfun] at hyder0
  convert hyder0 using 1
  rw [hC x, rhs_eq]
  unfold g
  ring

theorem p16 : p16_stmt := by
  intro y
  constructor
  · exact forward y
  · exact backward y

end

end awesome_exams.ma117.final.y2018_fall.p16
