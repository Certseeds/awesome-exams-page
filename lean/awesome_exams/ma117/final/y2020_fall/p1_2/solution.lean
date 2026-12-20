module

public import awesome_exams.ma117.final.y2020_fall.p1_2.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p1_2

open MeasureTheory

public section

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f _hf
    rfl
  · refine ⟨fun _ : ℝ => (1 : ℝ), continuous_const, ?_⟩
    have h1 : int01 (fun _ : ℝ => (1 : ℝ)) = 1 := by
      unfold int01
      rw [intervalIntegral.integral_const]
      norm_num
    have h2 : intSinSub (fun _ : ℝ => (1 : ℝ)) = Real.sin 1 := by
      unfold intSinSub
      have hcos : (∫ x in (0 : ℝ)..1,
            (fun _ : ℝ => (1 : ℝ)) (Real.sin x) * Real.cos x) =
          ∫ x in (0 : ℝ)..1, Real.cos x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp
      rw [hcos, integral_cos]
      simp
    have hsin : Real.sin 1 ≠ 1 := by
      have h := Real.abs_sin_lt_abs (x := (1 : ℝ)) one_ne_zero
      rw [abs_one] at h
      intro heq
      rw [heq, abs_one] at h
      exact lt_irrefl 1 h
    intro heq
    rw [h1, h2] at heq
    exact hsin heq.symm
  · intro f hf x
    have h := Continuous.deriv_integral f hf (0 : ℝ) x
    simpa using h
  · intro f hf x
    have hI : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) (f (x ^ 2)) (x ^ 2) :=
      (hf.integral_hasStrictDerivAt (0 : ℝ) (x ^ 2)).hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hcomp : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y ^ 2), f t)
        (f (x ^ 2) * (2 * x)) x := by
      have h := HasDerivAt.comp (h := fun y : ℝ => y ^ 2) x hI hsq
      convert h using 1
      ext y; rfl
    rw [hcomp.deriv]

end

end awesome_exams.ma117.final.y2020_fall.p1_2
