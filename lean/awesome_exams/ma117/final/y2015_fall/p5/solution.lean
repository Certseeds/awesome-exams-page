module

public import awesome_exams.ma117.final.y2015_fall.p5.statement

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p5

public section

private lemma sqrt_ratio_eq {x : ℝ} (hx3 : 0 < x - 3) (hx6 : 0 < 6 - x) :
    Real.sqrt ((6 - x) / (x - 3)) =
      Real.sqrt ((6 - x) * (x - 3)) / (x - 3) := by
  have h3 : 0 ≤ x - 3 := le_of_lt hx3
  have h6 : 0 ≤ 6 - x := le_of_lt hx6
  have hL : x - 3 ≠ 0 := ne_of_gt hx3
  have hsqrt3_ne : Real.sqrt (x - 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx3)
  have hP_sqrt : Real.sqrt ((6 - x) * (x - 3)) =
      Real.sqrt (6 - x) * Real.sqrt (x - 3) := Real.sqrt_mul h6 (x - 3)
  rw [Real.sqrt_div h6 (x - 3), hP_sqrt]
  have hsq : Real.sqrt (x - 3) ^ 2 = x - 3 := Real.sq_sqrt h3
  field_simp [hL, hsqrt3_ne]
  rw [hsq]

private lemma p5_deriv_algebra {x s r : ℝ} (hx1 : 3 < x)
    (hr : r ≠ 0)
    (hr2 : r ^ 2 = (6 - x) / (x - 3))
    (hsr : s = r * (x - 3)) :
    (9 - 2 * x) / (2 * s)
      - 3 * ((1 / (1 + r ^ 2)) * ((-3 / (x - 3) ^ 2) / (2 * r)))
      = r := by
  have hL : x - 3 ≠ 0 := by linarith
  have h1r : 1 + r ^ 2 ≠ 0 := by positivity
  rw [hsr]
  field_simp [hL, hr, h1r]
  rw [hr2]
  field_simp [hL]
  ring

theorem p5 : p5_stmt := by
  intro x hx1 hx2
  have hLpos : 0 < x - 3 := by linarith
  have h6pos : 0 < 6 - x := by linarith
  have hLne : x - 3 ≠ 0 := ne_of_gt hLpos
  have ha : HasDerivAt (fun y : ℝ => 6 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (6 : ℝ)
  have hb : HasDerivAt (fun y : ℝ => y - 3) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (3 : ℝ)
  have hP_der : HasDerivAt (fun y : ℝ => (6 - y) * (y - 3)) (9 - 2 * x) x := by
    have h := ha.mul hb
    convert h using 1
    ring
  have hH_der : HasDerivAt (fun y : ℝ => (6 - y) / (y - 3)) (-3 / (x - 3) ^ 2) x := by
    have h := ha.div hb hLne
    convert h using 1
    ring_nf
  have hPpos : 0 < (6 - x) * (x - 3) := mul_pos h6pos hLpos
  have hHpos : 0 < (6 - x) / (x - 3) := div_pos h6pos hLpos
  have hsqrtP : HasDerivAt (fun y : ℝ => Real.sqrt ((6 - y) * (y - 3)))
      ((9 - 2 * x) / (2 * Real.sqrt ((6 - x) * (x - 3)))) x :=
    hP_der.sqrt (ne_of_gt hPpos)
  have hsqrtH : HasDerivAt (fun y : ℝ => Real.sqrt ((6 - y) / (y - 3)))
      ((-3 / (x - 3) ^ 2) / (2 * Real.sqrt ((6 - x) / (x - 3)))) x :=
    hH_der.sqrt (ne_of_gt hHpos)
  have harctan : HasDerivAt
      (fun y : ℝ => Real.arctan (Real.sqrt ((6 - y) / (y - 3))))
      (1 / (1 + Real.sqrt ((6 - x) / (x - 3)) ^ 2) *
        ((-3 / (x - 3) ^ 2) / (2 * Real.sqrt ((6 - x) / (x - 3))))) x := by
    have h := (Real.hasDerivAt_arctan (Real.sqrt ((6 - x) / (x - 3)))).comp x hsqrtH
    convert h using 1
    funext y; rfl
  have hA := hsqrtP.sub (harctan.const_mul (3 : ℝ))
  change HasDerivAt antideriv5 _ x at hA
  have hsr : Real.sqrt ((6 - x) * (x - 3)) =
      Real.sqrt ((6 - x) / (x - 3)) * (x - 3) := by
    rw [sqrt_ratio_eq hLpos h6pos]
    field_simp [hLne]
  have hr2 : Real.sqrt ((6 - x) / (x - 3)) ^ 2 = (6 - x) / (x - 3) :=
    Real.sq_sqrt (le_of_lt hHpos)
  have hrne : Real.sqrt ((6 - x) / (x - 3)) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr hHpos)
  refine hA.congr_deriv ?_
  exact p5_deriv_algebra hx1 hrne hr2 hsr

end

end awesome_exams.ma117.final.y2015_fall.p5
