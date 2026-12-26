module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_4

@[expose] public section

set_option linter.dupNamespace false in
theorem p1_4 : p1_4_stmt := by
  intro x y z h
  have hden : x ^ 2 + y ^ 2 ≠ 0 := h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hasDerivAt_const x z).div ((hasDerivAt_pow 2 x).add_const (y ^ 2)) hden
    convert h1 using 1
    · rfl
    · field_simp
      ring
  · have h1 := (hasDerivAt_const y z).div ((hasDerivAt_pow 2 y).const_add (x ^ 2))
      (by simpa [add_comm] using hden)
    convert h1 using 1
    · ext t
      simp [u]
    · field_simp
      ring
  · have h1 := (hasDerivAt_id' z).div_const (x ^ 2 + y ^ 2)
    convert h1 using 1
    ext t
    simp [u]

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_4
