module

public import awesome_exams.ma117.midterm.y2021_fall.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p2_3

open Filter Topology

public section

theorem p2_3 : p2_3_stmt := by
  intro x hx hsin
  have hs : 0 < Real.sin x := hsin
  have hxpos : 0 < x := hx
  have hsqrt_sin_pos : 0 < Real.sqrt (Real.sin x) := Real.sqrt_pos_of_pos hs
  have hprod_pos : 0 < x * Real.sqrt (Real.sin x) := mul_pos hxpos hsqrt_sin_pos
  have hdsin : HasDerivAt (fun t : ℝ => Real.sqrt (Real.sin t))
      (Real.cos x / (2 * Real.sqrt (Real.sin x))) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hs)).comp x (Real.hasDerivAt_sin x)
    have hd : (1 / (2 * Real.sqrt (Real.sin x))) * Real.cos x
        = Real.cos x / (2 * Real.sqrt (Real.sin x)) := by ring
    rw [hd] at h
    simpa [Function.comp_def] using h
  have hprod : HasDerivAt (fun t : ℝ => t * Real.sqrt (Real.sin t))
      (Real.sqrt (Real.sin x) +
        x * (Real.cos x / (2 * Real.sqrt (Real.sin x)))) x := by
    have h := (hasDerivAt_id x).mul hdsin
    convert h using 1
    · funext t
      simp
    · simp
  have houter : HasDerivAt (fun t : ℝ => Real.sqrt (t * Real.sqrt (Real.sin t)))
      ((1 / (2 * Real.sqrt (x * Real.sqrt (Real.sin x)))) *
        (Real.sqrt (Real.sin x) +
          x * (Real.cos x / (2 * Real.sqrt (Real.sin x))))) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hprod_pos)).comp x hprod
    simpa [Function.comp_def] using h
  have hAne : Real.sqrt (Real.sin x) ≠ 0 := ne_of_gt hsqrt_sin_pos
  have hBne : Real.sqrt (x * Real.sqrt (Real.sin x)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hprod_pos)
  have hA2 : Real.sqrt (Real.sin x) ^ 2 = Real.sin x := Real.sq_sqrt (le_of_lt hs)
  have hAB : Real.sqrt (Real.sin x) * Real.sqrt (x * Real.sqrt (Real.sin x))
      = Real.sqrt (x * Real.sin x * Real.sqrt (Real.sin x)) := by
    rw [show x * Real.sin x * Real.sqrt (Real.sin x)
        = Real.sin x * (x * Real.sqrt (Real.sin x)) by ring,
      Real.sqrt_mul (le_of_lt hs) (x * Real.sqrt (Real.sin x))]
  have hEq :
      (1 / (2 * Real.sqrt (x * Real.sqrt (Real.sin x)))) *
        (Real.sqrt (Real.sin x) +
          x * (Real.cos x / (2 * Real.sqrt (Real.sin x))))
      = (2 * Real.sin x + x * Real.cos x) /
          (4 * Real.sqrt (x * Real.sin x * Real.sqrt (Real.sin x))) := by
    calc
      (1 / (2 * Real.sqrt (x * Real.sqrt (Real.sin x)))) *
          (Real.sqrt (Real.sin x) +
            x * (Real.cos x / (2 * Real.sqrt (Real.sin x))))
          = (2 * Real.sqrt (Real.sin x) ^ 2 + x * Real.cos x) /
              (4 * (Real.sqrt (Real.sin x) *
                Real.sqrt (x * Real.sqrt (Real.sin x)))) := by
            field_simp [hAne, hBne]
            ring
      _ = (2 * Real.sin x + x * Real.cos x) /
            (4 * Real.sqrt (x * Real.sin x * Real.sqrt (Real.sin x))) := by
            rw [hA2, hAB]
  convert houter using 1
  exact hEq.symm

end

end awesome_exams.ma117.midterm.y2021_fall.p2_3
