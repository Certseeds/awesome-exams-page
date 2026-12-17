module

public import awesome_exams.ma111.midterm.y2020_spring.p3.statement
-- 开发期可加其他 import，后续精简

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p3

public section

theorem p3 : p3_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · -- `jordanJ = !![1, 0, 0; 0, -2, 1; 0, 0, -2]`，取 `a = 1`, `b = -2` 匹配第三个析取支。
    refine Or.inr (Or.inr (Or.inl ⟨1, -2, ?_⟩))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordanJ]
  · -- `det matP = -3 ≠ 0`。
    simp [matP, Matrix.det_fin_three]
    norm_num
  · -- 逐项验证 `matA * matP = matP * jordanJ`。
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, matP, jordanJ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

end

end awesome_exams.ma111.midterm.y2020_spring.p3
