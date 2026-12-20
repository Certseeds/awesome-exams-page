module

public import awesome_exams.ma117.final.y2020_fall.p4.statement

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p4

public section

private lemma hasDerivAt_p4Sol (x : ℝ) :
    HasDerivAt p4Sol (3 * x * Real.exp (-x) * (-x ^ 2 + 4 * x - 2)) x := by
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hlin : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 1
  have hq1 : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (3 * (2 * x)) x := by
    simpa using hx2.const_mul 3
  have hq : HasDerivAt (fun y : ℝ => 3 * y ^ 2 * (y - 1))
      (3 * (2 * x) * (x - 1) + 3 * x ^ 2 * 1) x := by
    exact hq1.fun_mul hlin
  have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := by
    convert (hasDerivAt_id x).neg using 1
    ext y; rfl
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    hneg.exp
  have h := hq.fun_mul hexp
  unfold p4Sol
  convert h using 1
  ring

private lemma hasDerivAt_F4 (y : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hdy : DifferentiableAt ℝ y x)
    (heq : x * deriv y x + (x - 2) * y x = 3 * x ^ 3 * Real.exp (-x)) :
    HasDerivAt (fun z : ℝ => Real.exp z / z ^ 2 * y z - 3 * (z - 1)) 0 x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hexp : HasDerivAt (fun z : ℝ => Real.exp z) (Real.exp x) x := by
    simpa using Real.hasDerivAt_exp x
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hquot : HasDerivAt (fun z : ℝ => Real.exp z / z ^ 2)
      ((Real.exp x * x ^ 2 - Real.exp x * (2 * x)) / (x ^ 2) ^ 2) x := by
    simpa using hexp.fun_div hsq hx2ne
  have hprod : HasDerivAt (fun z : ℝ => Real.exp z / z ^ 2 * y z)
      (((Real.exp x * x ^ 2 - Real.exp x * (2 * x)) / (x ^ 2) ^ 2) * y x +
        (Real.exp x / x ^ 2) * deriv y x) x := by
    simpa using hquot.fun_mul hdy.hasDerivAt
  have hlin : HasDerivAt (fun z : ℝ => 3 * (z - 1)) 3 x := by
    have h := (hasDerivAt_id x).sub_const 1
    have h2 := h.const_mul 3
    simpa using h2
  have h := hprod.fun_sub hlin
  refine h.congr_deriv ?_
  have hD : (((Real.exp x * x ^ 2 - Real.exp x * (2 * x)) / (x ^ 2) ^ 2) * y x +
        (Real.exp x / x ^ 2) * deriv y x) - 3 = 0 := by
    have hD' : (((Real.exp x * x ^ 2 - Real.exp x * (2 * x)) / (x ^ 2) ^ 2) * y x +
        (Real.exp x / x ^ 2) * deriv y x) - 3 =
        (Real.exp x / x ^ 3) * (x * deriv y x + (x - 2) * y x) - 3 := by
      field_simp [hx0]
      ring
    rw [hD', heq, Real.exp_neg]
    field_simp [hx0, Real.exp_ne_zero]
    ring
  exact hD

theorem p4 : p4_stmt := by
  unfold p4_stmt
  constructor
  · unfold IsSolution4
    constructor
    · unfold p4Sol
      norm_num
    · intro x hx
      have hd := hasDerivAt_p4Sol x
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      unfold p4Sol
      ring
  · rintro y ⟨hy1, hydiff_eq⟩ x hx
    have hdiff : ∀ z, 0 < z → DifferentiableAt ℝ y z := fun z hz => (hydiff_eq z hz).1
    have heq : ∀ z, 0 < z → z * deriv y z + (z - 2) * y z = 3 * z ^ 3 * Real.exp (-z) :=
      fun z hz => (hydiff_eq z hz).2
    let F : ℝ → ℝ := fun z => Real.exp z / z ^ 2 * y z - 3 * (z - 1)
    have hFderiv : ∀ z, 0 < z → HasDerivAt F 0 z := by
      intro z hz
      exact hasDerivAt_F4 y z hz (hdiff z hz) (heq z hz)
    have hFdiff : DifferentiableOn ℝ F (Set.Ioi 0) :=
      fun z hz => (hFderiv z hz).differentiableAt.differentiableWithinAt
    have hFzero : (Set.Ioi (0 : ℝ)).EqOn (deriv F) 0 := by
      intro z hz
      exact (hFderiv z hz).deriv
    have hFx : F x = F 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hFdiff hFzero hx
        (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))
    have hF1 : F 1 = 0 := by
      dsimp [F]
      rw [hy1]
      norm_num
    rw [hF1] at hFx
    have hFx0 : Real.exp x / x ^ 2 * y x - 3 * (x - 1) = 0 := by
      simpa [F] using hFx
    have hx0 : x ≠ 0 := hx.ne'
    have hexpne : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hmul : Real.exp x * y x = 3 * (x - 1) * x ^ 2 := by
      have h' := hFx0
      field_simp [hx0] at h'
      linarith
    have hdiv : y x = (3 * (x - 1) * x ^ 2) / Real.exp x := by
      rw [eq_div_iff hexpne, mul_comm]
      exact hmul
    rw [hdiv]
    unfold p4Sol
    rw [Real.exp_neg, div_eq_mul_inv]
    ring

end

end awesome_exams.ma117.final.y2020_fall.p4
