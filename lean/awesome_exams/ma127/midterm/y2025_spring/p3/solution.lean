module

public import awesome_exams.ma127.midterm.y2025_spring.p3.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p3

@[expose] public section

open Filter
open scoped Topology

theorem p3 : p3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [r3]
  · ext i
    fin_cases i <;> simp [v3]
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [r3, v3] using hasDerivAt_id' t
    · simpa [r3, v3] using hasDerivAt_id' t
    · have h2 : HasDerivAt (fun s : ℝ => 10 - (3 / 2) * s ^ 2)
          (0 - (3 / 2) * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_const t (10 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))
      have heq : (fun s : ℝ => 10 - 3 * s ^ 2 / 2) =ᶠ[𝓝 t]
          (fun s : ℝ => 10 - (3 / 2) * s ^ 2) :=
        Filter.Eventually.of_forall fun s => by ring
      have h := h2.congr_of_eventuallyEq heq
      have hderiv : 0 - (3 / 2) * (2 * t ^ (2 - 1)) = -(3 * t) := by
        simp
        ring
      simpa [r3, v3] using h.congr_deriv hderiv
  · intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [v3, a3] using hasDerivAt_const t (1 : ℝ)
    · simpa [v3, a3] using hasDerivAt_const t (1 : ℝ)
    · simpa [v3, a3] using (hasDerivAt_id' t).const_mul (-3 : ℝ)

end

end awesome_exams.ma127.midterm.y2025_spring.p3
