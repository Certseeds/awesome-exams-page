module

public import awesome_exams.ma117.final.y2018_fall.p9.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p9

public section

private lemma hasDerivAt_poly (x : ℝ) : HasDerivAt poly (2 * x + 1) x := by
  unfold poly
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h := (h2.add h1).sub_const 1
  convert h using 1

private lemma deriv_poly (x : ℝ) : deriv poly x = 2 * x + 1 :=
  (hasDerivAt_poly x).deriv

private lemma newtonStep_eq (x : ℝ) : newtonStep x = x - poly x / (2 * x + 1) := by
  unfold newtonStep
  rw [deriv_poly]

theorem p9 : p9_stmt := by
  have hx1 : x1 = 2 / 3 := by
    rw [x1, newtonStep_eq]
    norm_num [x0, poly]
  have hx2 : x2 = 13 / 21 := by
    rw [x2, newtonStep_eq, hx1]
    norm_num [poly]
  have hrpos : 0 < r := by
    have hsqrt : 1 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    simp only [r]
    linarith
  have hreq : r * (1 - r) = 2 * r - 1 := by
    simp only [r]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    ring_nf
    rw [hsq]
    ring
  have hrpoly : poly r = 0 := by
    unfold poly
    linarith
  have huniq : ∃! x : ℝ, 0 < x ∧ poly x = 0 := by
    refine ⟨r, ⟨hrpos, hrpoly⟩, ?_⟩
    rintro x ⟨hxpos, hxpoly⟩
    have hdiff : (x - r) * (x + r + 1) = poly x - poly r := by
      unfold poly
      ring
    have hsum : 0 < x + r + 1 := by linarith
    have hmul0 : (x - r) * (x + r + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hsub | hpos0
    · linarith
    · linarith
  exact ⟨rfl, hx1, hx2, rfl, hrpos, hreq, huniq⟩

end

end awesome_exams.ma117.final.y2018_fall.p9
