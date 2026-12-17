module

public import awesome_exams.ma111.midterm.y2024_spring.p2.statement

import Mathlib.LinearAlgebra.Isomorphisms

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2024_spring.p2

universe u v

public section

/-- 第 2 题（第二同构定理）：`(A ⊔ B)/B ≃ₗ[K] A/(A ⊓ B)`。
由 Mathlib 的 `LinearMap.quotientInfEquivSupQuotient` 取对称得到。 -/
theorem p2 : p2_stmt.{u, v} := by
  intro K _ X _ _ A B
  refine ⟨?_⟩
  simpa [supQuot, infQuot] using
    (LinearMap.quotientInfEquivSupQuotient (R := K) (M := X) A B).symm

end

end awesome_exams.ma111.midterm.y2024_spring.p2
