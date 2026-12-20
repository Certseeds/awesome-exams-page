module

public import awesome_exams.ma103.final.y2024_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p7

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 第 7 题

题面：设 $A, B$ 为 $n \times n$ 实矩阵，迹 $\operatorname{tr}(A) = \sum_i a_{ii}$。
- 7-a：若 $A$ 与 $B$ 相似，证明 $\operatorname{tr}(A) = \operatorname{tr}(B)$；
- 7-b：设 $A, B$ 为实对称半正定矩阵，证明 $\operatorname{tr}(AB) \ge 0$；
- 7-c：设 $A, B$ 为实对称半正定矩阵且 $\operatorname{tr}(AB) = 0$，证明 $AB = 0$。

说明：对实对称半正定矩阵 $A, B$，$\operatorname{tr}(AB) = \|A^{1/2} B^{1/2}\|_F^2 \ge 0$；
当且仅当 $A^{1/2} B^{1/2} = 0$（等价于 $AB = 0$）时取等号（7-c）。
-/

/-- 7-a：相似的 $n \times n$ 实矩阵具有相等的迹。 -/
abbrev p7_a_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    IsSimilar A B → Matrix.trace A = Matrix.trace B

/-- 7-b：对实对称半正定矩阵 $A, B$，有 $\operatorname{tr}(AB) \ge 0$。 -/
abbrev p7_b_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    IsPosSemidefinite A → IsPosSemidefinite B → 0 ≤ Matrix.trace (A * B)

/-- 7-c：对实对称半正定矩阵 $A, B$，若 $\operatorname{tr}(AB) = 0$，则 $AB = 0$。 -/
abbrev p7_c_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    IsPosSemidefinite A → IsPosSemidefinite B →
      Matrix.trace (A * B) = 0 → A * B = 0

/-- 第 7 题总命题：7-a（相似保迹）、7-b（半正定乘积迹非负）与
7-c（迹为零蕴含乘积为零）的合取。 -/
abbrev p7_stmt : Prop :=
  p7_a_stmt ∧ p7_b_stmt ∧ p7_c_stmt

end

end awesome_exams.ma103.final.y2024_spring.p7
