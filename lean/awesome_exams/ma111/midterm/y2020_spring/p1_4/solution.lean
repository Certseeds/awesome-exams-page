module

public import awesome_exams.ma111.midterm.y2020_spring.p1_4.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_4

public section

/-- 在有序基 $B = (1, X, X^2)$ 下逐项计算 Gram 矩阵
`gram i j = φ (basisB i) (basisB j)` 的 9 个条目，得到
$\begin{pmatrix} 0 & 0 & 0 \\ 3 & 3 & 5 \\ 6 & 10 & 18 \end{pmatrix}$。 -/
theorem p1_4 : p1_4_stmt := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, phi, LinearMap.mk₂_apply, basisB, derivEval, evalAt,
      Polynomial.degreeLT.basis_val, Fin.sum_univ_three] <;>
    norm_num

end

end awesome_exams.ma111.midterm.y2020_spring.p1_4
