module

public import awesome_exams.ma127.final.y2022_spring.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2022_spring.p5

public section

private lemma hasDerivAt_dir (v1 v2 : ℝ) :
    HasDerivAt (fun t : ℝ => f5 ((3 : ℝ) + t * v1, (2 : ℝ) + t * v2))
      (2 * v1 + 7 * v2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (3 : ℝ) + t * v1) v1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const v1 |>.const_add 3
  have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) + t * v2) v2 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const v2 |>.const_add 2
  have hprod : HasDerivAt
      (fun t : ℝ => ((3 : ℝ) + t * v1) * ((2 : ℝ) + t * v2))
      (v1 * ((2 : ℝ) + 0 * v2) + ((3 : ℝ) + 0 * v1) * v2) 0 :=
    h1.mul h2
  have hsq : HasDerivAt (fun t : ℝ => ((2 : ℝ) + t * v2) * ((2 : ℝ) + t * v2))
      (v2 * ((2 : ℝ) + 0 * v2) + ((2 : ℝ) + 0 * v2) * v2) 0 :=
    h2.mul h2
  have hsum := hprod.add hsq
  have hfun : (fun t : ℝ => f5 ((3 : ℝ) + t * v1, (2 : ℝ) + t * v2)) =
      fun t : ℝ => ((3 : ℝ) + t * v1) * ((2 : ℝ) + t * v2) +
        ((2 : ℝ) + t * v2) * ((2 : ℝ) + t * v2) := by
    funext t
    simp only [f5]
    ring
  rw [hfun]
  convert hsum using 1
  ring

private lemma dirDeriv_eq (v : ℝ × ℝ) :
    dirDeriv5 ((3 : ℝ), (2 : ℝ)) v = 2 * v.1 + 7 * v.2 := by
  unfold dirDeriv5
  rw [(hasDerivAt_dir v.1 v.2).deriv]

theorem p5 : p5_stmt := by
  have h53 : Real.sqrt 53 ^ 2 = 53 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_pow, h53]
    norm_num
  · rw [div_pow, div_pow, h53]
    norm_num
  · intro v hv
    rw [dirDeriv_eq]
    have hsne : Real.sqrt 53 ≠ 0 := by positivity
    constructor
    · intro hlin
      have hv1 : v.1 = -(7 / 2) * v.2 := by linarith
      have hv2sq : v.2 ^ 2 = (2 / Real.sqrt 53) ^ 2 := by
        rw [div_pow, h53]
        have hv2 : v.2 ^ 2 = 4 / 53 := by
          rw [hv1] at hv
          field_simp at hv
          nlinarith
        rw [hv2]
        norm_num
      have hv2cases := sq_eq_sq_iff_eq_or_eq_neg.mp hv2sq
      rcases hv2cases with hv2 | hv2
      · left
        refine ⟨?_, hv2⟩
        rw [hv1, hv2]
        field_simp
      · right
        refine ⟨?_, ?_⟩
        · rw [hv1, hv2]
          field_simp
        · rw [hv2]
          ring
    · rintro (⟨hv1, hv2⟩ | ⟨hv1, hv2⟩)
      · rw [hv1, hv2]
        field_simp
        ring
      · rw [hv1, hv2]
        field_simp
        ring

end

end awesome_exams.ma127.final.y2022_spring.p5
