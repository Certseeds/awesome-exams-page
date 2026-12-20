module

public import awesome_exams.ma117.final.y2021_fall.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p2_1

open Polynomial

public section

private lemma iteratedDeriv_poly (n : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => p.eval y) x = (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun y : ℝ => p.eval y) = fun y : ℝ => p.derivative.eval y := by
        funext y
        exact (Polynomial.hasDerivAt p y).deriv
      rw [hderiv, ih p.derivative]
      rw [Function.iterate_succ_apply]

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  have h : f2_1 = fun x : ℝ =>
      (C (24 : ℝ) + C 50 * (X : ℝ[X]) ^ 2 + C 35 * (X : ℝ[X]) ^ 4 +
        C 10 * (X : ℝ[X]) ^ 6 + (X : ℝ[X]) ^ 8).eval x := by
    funext x
    simp [f2_1]
    ring
  rw [h, iteratedDeriv_poly]
  let p0 : ℝ[X] := C (24 : ℝ) + C 50 * (X : ℝ[X]) ^ 2 + C 35 * (X : ℝ[X]) ^ 4 +
    C 10 * (X : ℝ[X]) ^ 6 + (X : ℝ[X]) ^ 8
  let p1 : ℝ[X] := C 100 * (X : ℝ[X]) + C 140 * (X : ℝ[X]) ^ 3 +
    C 60 * (X : ℝ[X]) ^ 5 + C 8 * (X : ℝ[X]) ^ 7
  let p2 : ℝ[X] := C 100 + C 420 * (X : ℝ[X]) ^ 2 + C 300 * (X : ℝ[X]) ^ 4 +
    C 56 * (X : ℝ[X]) ^ 6
  let p3 : ℝ[X] := C 840 * (X : ℝ[X]) + C 1200 * (X : ℝ[X]) ^ 3 +
    C 336 * (X : ℝ[X]) ^ 5
  let p4 : ℝ[X] := C 840 + C 3600 * (X : ℝ[X]) ^ 2 + C 1680 * (X : ℝ[X]) ^ 4
  let p5 : ℝ[X] := C 7200 * (X : ℝ[X]) + C 6720 * (X : ℝ[X]) ^ 3
  let p6 : ℝ[X] := C 7200 + C 20160 * (X : ℝ[X]) ^ 2
  have d1 : Polynomial.derivative p0 = p1 := by
    simp only [p0, p1, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_X_pow, Polynomial.derivative_C, Nat.cast_ofNat]
    ring_nf
  have d2 : Polynomial.derivative p1 = p2 := by
    simp only [p1, p2, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C_mul_X, Nat.cast_ofNat]
    ring_nf
  have d3 : Polynomial.derivative p2 = p3 := by
    simp only [p2, p3, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C, Nat.cast_ofNat]
    ring_nf
  have d4 : Polynomial.derivative p3 = p4 := by
    simp only [p3, p4, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C_mul_X, Nat.cast_ofNat]
    ring_nf
  have d5 : Polynomial.derivative p4 = p5 := by
    simp only [p4, p5, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C, Nat.cast_ofNat]
    ring_nf
  have d6 : Polynomial.derivative p5 = p6 := by
    simp only [p5, p6, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C_mul_X, Nat.cast_ofNat]
    ring_nf
  change (Polynomial.derivative^[6] p0).eval 0 = (7200 : ℝ)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [d1]
  rw [d2]
  rw [d3]
  rw [d4]
  rw [d5]
  rw [d6]
  simp [p6]

end

end awesome_exams.ma117.final.y2021_fall.p2_1
