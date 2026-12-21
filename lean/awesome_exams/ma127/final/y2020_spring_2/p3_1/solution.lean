module

public import awesome_exams.ma127.final.y2020_spring_2.p3_1.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_1

public section

private lemma grad_ellipsoid (x y z : ℝ) :
    grad3_1 ellipsoidEq3_1 x y z = (6 * x, 2 * y, 2 * z) := by
  unfold grad3_1 ellipsoidEq3_1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hx : HasDerivAt (fun t : ℝ => 3 * t ^ 2 + y ^ 2 + z ^ 2 - 16) (6 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * x) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
        convert h using 1
        ring
      have h2 := ((h1.add_const (y ^ 2)).add_const (z ^ 2)).sub_const (16 : ℝ)
      exact h2
    exact hx.deriv
  · have hy : HasDerivAt (fun t : ℝ => 3 * x ^ 2 + t ^ 2 + z ^ 2 - 16) (2 * y) y := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have h2 := ((h1.const_add (3 * x ^ 2)).add_const (z ^ 2)).sub_const (16 : ℝ)
      exact h2
    exact hy.deriv
  · have hz : HasDerivAt (fun t : ℝ => 3 * x ^ 2 + y ^ 2 + t ^ 2 - 16) (2 * z) z := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have h2 := (h1.const_add (3 * x ^ 2 + y ^ 2)).sub_const (16 : ℝ)
      exact h2
    exact hz.deriv

private lemma grad_plane (lam x y z : ℝ) :
    grad3_1 (planeEq3_1 lam) x y z = (3, lam, -3) := by
  unfold grad3_1 planeEq3_1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hx : HasDerivAt (fun t : ℝ => 3 * t + lam * y - 3 * z + 16) 3 x := by
      have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
        simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      exact ((h1.add_const (lam * y)).sub_const (3 * z)).add_const (16 : ℝ)
    exact hx.deriv
  · have hy : HasDerivAt (fun t : ℝ => 3 * x + lam * t - 3 * z + 16) lam y := by
      have h1 : HasDerivAt (fun t : ℝ => lam * t) lam y := by
        simpa using (hasDerivAt_id y).const_mul lam
      exact ((h1.const_add (3 * x)).sub_const (3 * z)).add_const (16 : ℝ)
    exact hy.deriv
  · have hz : HasDerivAt (fun t : ℝ => 3 * x + lam * y - 3 * t + 16) (-3) z := by
      have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 z := by
        simpa using (hasDerivAt_id z).const_mul (3 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => 3 * x + lam * y - 3 * t) (-3) z := by
        simpa using h1.const_sub (3 * x + lam * y)
      exact h2.add_const (16 : ℝ)
    exact hz.deriv

theorem p3_1 : p3_1_stmt := by
  intro lam
  constructor
  · intro h
    unfold IsTangentPlane3_1 at h
    obtain ⟨x0, y0, z0, hell, hplane, _, _, c, _, h1, h2, h3⟩ := h
    rw [grad_ellipsoid, grad_plane] at h1 h2 h3
    dsimp only at h1 h2 h3
    unfold ellipsoidEq3_1 at hell
    unfold planeEq3_1 at hplane
    have hx : x0 = c / 2 := by linarith
    have hy : y0 = c * lam / 2 := by linarith
    have hz : z0 = -(3 * c) / 2 := by linarith
    rw [hx, hy, hz] at hell hplane
    ring_nf at hell hplane
    have hA : c * (lam ^ 2 + 12) = -32 := by nlinarith [hplane]
    have hB : c ^ 2 * (lam ^ 2 + 12) = 64 := by nlinarith [hell]
    have hc : c = -2 := by nlinarith [hA, hB]
    have hlam : lam ^ 2 = 4 := by nlinarith [hA, hc]
    have hfac : (lam - 2) * (lam + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · left
      linarith
    · right
      linarith
  · intro hlam
    unfold IsTangentPlane3_1
    rcases hlam with h | h
    · subst lam
      refine ⟨-1, -2, 3, ?_, ?_, ?_, ?_, -2, by norm_num, ?_, ?_, ?_⟩
      · unfold ellipsoidEq3_1; norm_num
      · unfold planeEq3_1; norm_num
      · rw [grad_ellipsoid]; norm_num
      · rw [grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num
    · subst lam
      refine ⟨-1, 2, 3, ?_, ?_, ?_, ?_, -2, by norm_num, ?_, ?_, ?_⟩
      · unfold ellipsoidEq3_1; norm_num
      · unfold planeEq3_1; norm_num
      · rw [grad_ellipsoid]; norm_num
      · rw [grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num
      · rw [grad_ellipsoid, grad_plane]; norm_num

end

end awesome_exams.ma127.final.y2020_spring_2.p3_1
