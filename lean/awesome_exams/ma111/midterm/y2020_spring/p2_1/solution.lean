module

public import awesome_exams.ma111.midterm.y2020_spring.p2_1.statement
-- 开发期可加其他 import，后续精简

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_1

public section

theorem p2_1 : p2_1_stmt := by
  intro V _ _ _ A c μ
  -- 关键是算子恒等式：`(A + c • 1) - (μ + c) • 1 = A - μ • 1`。
  have h : (A + c • (1 : Module.End ℂ V)) - (μ + c) • (1 : Module.End ℂ V) =
      A - μ • (1 : Module.End ℂ V) := by
    ext x
    simp [sub_eq_add_neg, add_smul, add_assoc, add_comm]
  -- `genEigenspace` 只通过算子 `f - μ • 1` 定义，故代回 `h` 即得两子空间相等。
  rw [fullGenEigenspace, fullGenEigenspace]
  simp only [Module.End.genEigenspace, h]

end

end awesome_exams.ma111.midterm.y2020_spring.p2_1
