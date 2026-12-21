module

public import awesome_exams.ma127.final.y2025_spring.p2_3.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p2_3

public section

private lemma dot3_self_eq (v : P3) : dot3 v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  unfold dot3
  rw [Fin.sum_univ_three]
  ring

private lemma dirDeriv23_eq (u : P3) : dirDeriv23 u = 2 * u 0 + u 1 := by
  unfold dirDeriv23
  have hfun : (fun t : ℝ => f23 (fun i : Fin 3 => point23 i + t * u i)) =
      fun t : ℝ => (1 + t * u 0) ^ 2 * Real.exp (t * u 1) +
        Real.cos ((t * u 1) ^ 2 + (t * u 2) ^ 2) := by
    funext t
    simp [f23, point23]
  rw [hfun]
  have h0 : HasDerivAt (fun t : ℝ => 1 + t * u 0) (u 0) 0 := by
    have h : HasDerivAt (fun t : ℝ => t * u 0) (u 0) 0 := by
      simpa [one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (u 0)
    simpa using h.const_add 1
  have h1 : HasDerivAt (fun t : ℝ => t * u 1) (u 1) 0 := by
    simpa [one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (u 1)
  have h2 : HasDerivAt (fun t : ℝ => t * u 2) (u 2) 0 := by
    simpa [one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (u 2)
  have hsq : HasDerivAt (fun t : ℝ => (1 + t * u 0) ^ 2) (2 * u 0) 0 := by
    have h := h0.pow 2
    convert h using 1
    norm_num
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * u 1)) (u 1) 0 := by
    have h := h1.exp
    convert h using 1
    norm_num
  have hprod := hsq.mul hexp
  have hsq1 : HasDerivAt (fun t : ℝ => (t * u 1) ^ 2) (0 : ℝ) 0 := by
    have h := h1.pow 2
    convert h using 1
    ring
  have hsq2 : HasDerivAt (fun t : ℝ => (t * u 2) ^ 2) (0 : ℝ) 0 := by
    have h := h2.pow 2
    convert h using 1
    ring
  have harg := hsq1.add hsq2
  have hcos : HasDerivAt (fun t : ℝ => Real.cos ((t * u 1) ^ 2 + (t * u 2) ^ 2)) (0 : ℝ) 0 := by
    have h := harg.cos
    convert h using 1
    norm_num
  have hsum := hprod.add hcos
  have hderiv := hsum.deriv
  convert hderiv using 1
  simp

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt MaxDirectionalDerivative23
  let uStar : P3 := ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0]
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hssq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨uStar, ?_, ?_, ?_⟩
  · unfold IsUnitDir23
    rw [dot3_self_eq]
    simp [uStar]
    field_simp [hs.ne']
    nlinarith
  · rw [dirDeriv23_eq]
    simp [uStar]
    field_simp [hs.ne']
    nlinarith
  · intro v hv
    rw [dirDeriv23_eq]
    have hvsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      rw [← dot3_self_eq]
      exact hv
    have hsq : (2 * v 0 + v 1) ^ 2 ≤ 5 := by
      have h1 : 0 ≤ (v 0 - 2 * v 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq

end

end awesome_exams.ma127.final.y2025_spring.p2_3
