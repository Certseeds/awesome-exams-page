module

public import awesome_exams.ma127.midterm.y2023_spring.p2_3.statement
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_3

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [r23]
  · ext i
    fin_cases i <;> simp [v23]
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [v23, a23] using Real.hasDerivAt_exp t
    · have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h' := h.div_const 2
      convert h' using 1
      · simp [v23]
      · simp [a23]
    · have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (2 * x))
          (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t h2
      have h := ((hasDerivAt_const t (1 : ℝ)).sub hcos).div_const 2
      convert h using 1
      · simp [v23]
      · simp [a23]
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h : HasDerivAt (fun x : ℝ => Real.exp x - 1) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).sub_const 1
      simpa [r23, v23] using h
    · have h : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have h' := h.div_const 6
      convert h' using 1
      · simp [r23]
      · simp [v23]
        ring
    · have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * x))
          (Real.cos (2 * t) * 2) t :=
        (Real.hasDerivAt_sin (2 * t)).comp t h2
      have hid : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      have h := hid.sub (hsin.div_const 4)
      convert h using 1
      · funext x
        simp [r23]
      · simp [v23]
        ring

end

end awesome_exams.ma127.midterm.y2023_spring.p2_3
