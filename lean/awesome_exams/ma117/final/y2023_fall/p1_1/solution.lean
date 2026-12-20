module

public import awesome_exams.ma117.final.y2023_fall.p1_1.statement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p1_1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  intro f hf
  have hleft : HasDerivAt (fun x : ℝ => 1 - x) (-1) (0 : ℝ) := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    convert h using 1
    · funext x; simp
    · norm_num
  have hright : HasDerivAt (fun x : ℝ => 1 + x) (1 : ℝ) (0 : ℝ) := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    convert h using 1
    · funext x; simp
    · norm_num
  have hL : HasDerivAt (fun x : ℝ => f (1 - x)) (-2) (0 : ℝ) := by
    have hf' : HasDerivAt f 2 (1 - 0) := by simpa using hf
    have h := hf'.comp (0 : ℝ) hleft
    convert h using 1
    · funext x; simp
    · norm_num
  have hR : HasDerivAt (fun x : ℝ => f (1 + x)) (2 : ℝ) (0 : ℝ) := by
    have hf' : HasDerivAt f 2 (1 + 0) := by simpa using hf
    have h := hf'.comp (0 : ℝ) hright
    convert h using 1
    · funext x; simp
    · norm_num
  have hnum : HasDerivAt (fun x : ℝ => f (1 - x) - f (1 + x)) (-4) (0 : ℝ) := by
    have h := hL.sub hR
    convert h using 1
    norm_num
  have hlim := hnum.tendsto_slope_zero
  have hfun : (fun t : ℝ => t⁻¹ • ((fun x : ℝ => f (1 - x) - f (1 + x)) (0 + t) -
        (fun x : ℝ => f (1 - x) - f (1 + x)) 0)) =
      fun x : ℝ => (f (1 - x) - f (1 + x)) / x := by
    funext x
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hfun] at hlim
  exact hlim

end

end awesome_exams.ma117.final.y2023_fall.p1_1
