module

public import awesome_exams.ma111.midterm.y2022_spring.p3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2022_spring.p3

public section

/-- 第 3 题：构造显式可逆矩阵
$P = \begin{pmatrix} -2 & 1 & 0 \\ -4 & 0 & 0 \\ -2 & 0 & 1 \end{pmatrix}$
使 $A P = P J$，其中列向量 $p_0 = (-2,-4,-2)^T$ 是特征向量（$N p_0 = 0$），
$p_1 = (1,0,0)^T$ 满足 $N p_1 = p_0$，$p_2 = (0,0,1)^T$ 是另一特征向量，
$N = A - 2I$ 且 $N^2 = 0$。 -/
theorem p3 : p3_stmt := by
  refine ⟨!![-2, 1, 0; -4, 0, 0; -2, 0, 1], ?_, ?_⟩
  · simp [Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA, jordan, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

end

end awesome_exams.ma111.midterm.y2022_spring.p3
