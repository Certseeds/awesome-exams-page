module

public import awesome_exams.ma103.midterm.y2023_fall.p2_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_2

open scoped Matrix

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  intro n A B C D hA hB hM
  rw [Matrix.fromBlocks_multiply] at hM
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hM
  have hrow : A * D + C * B⁻¹ = 0 := by
    ext i j
    have h := congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
    simpa using h
  have h2 := congrArg (fun M => A⁻¹ * M) hrow
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hA, Matrix.one_mul, Matrix.mul_zero] at h2
  have h3 : D + A⁻¹ * C * B⁻¹ = 0 := by
    simpa [Matrix.mul_assoc] using h2
  simpa [neg_mul] using eq_neg_of_add_eq_zero_left h3

end

end awesome_exams.ma103.midterm.y2023_fall.p2_2
