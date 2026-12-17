module

public import awesome_exams.ma111.midterm.y2020_spring.p2_3.statement
-- 开发期可加其他 import，后续精简

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_3

public section

/-- 取反例 $a = 1$：$A(1) = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$
可被 $P = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ 对角化为
$\operatorname{diag}(1, 2)$，与命题断言中“可对角化当且仅当 $a = 0$”矛盾。 -/
theorem p2_3 : p2_3_stmt := by
  intro h
  have h1 : IsDiagonalizable (matA 1) ↔ (1 : ℂ) = 0 := h 1
  have hD1 : IsDiagonalizable (matA 1) := by
    refine ⟨!![1, 1; 0, 1], ![1, 2], ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matA, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  exact one_ne_zero (h1.mp hD1)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_3
