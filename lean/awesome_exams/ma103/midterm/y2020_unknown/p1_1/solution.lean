module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_1

open scoped Matrix

public section

theorem p1_1 : p1_1_stmt := by
  intro m n A b hS
  obtain ⟨x₁, hx₁⟩ := hS.nonempty
  have hInf : ({x : Fin n → ℝ | Matrix.mulVec A x = b} \ {x₁}).Infinite :=
    hS.sdiff (Set.finite_singleton x₁)
  obtain ⟨x₂, hx₂S, hx₂ne⟩ := hInf.nonempty
  have hx₂b : Matrix.mulVec A x₂ = b := hx₂S
  have hx₂ne' : x₂ ≠ x₁ := by
    simpa using hx₂ne
  refine ⟨x₁ - x₂, sub_ne_zero.mpr ?_, ?_⟩
  · intro h
    exact hx₂ne' h.symm
  · have hx₁b : Matrix.mulVec A x₁ = b := hx₁
    rw [Matrix.mulVec_sub, hx₁b, hx₂b, sub_self]

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_1
