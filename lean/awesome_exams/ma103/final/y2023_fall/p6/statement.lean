module

public import awesome_exams.ma103.final.y2023_fall.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p6

open scoped Matrix

@[expose] public section

/-- 第 6-a 题：对任意实数 $\lambda$，矩阵 $A_\lambda$ 是实对称矩阵，且对任意
$x = (x_1,x_2,x_3)$ 有 $f(x) = x^{\top} A_\lambda x$。 -/
abbrev p6_a_stmt : Prop :=
  ∀ lam : ℝ, Matrix.IsSymm (matA6 lam) ∧
    (∀ x : Fin 3 → ℝ, quadForm (matA6 lam) x = f6 lam x)

/-- 第 6-b 题：二次型 $f$（对应 $A_\lambda$）负定当且仅当 $\lambda < -1$。 -/
abbrev p6_b_stmt : Prop :=
  ∀ lam : ℝ, IsNegativeDefinite (matA6 lam) ↔ lam < -1

/-- 第 6 题总命题：`6-a` 与 `6-b` 的合取。 -/
abbrev p6_stmt : Prop :=
  p6_a_stmt ∧ p6_b_stmt

end

end awesome_exams.ma103.final.y2023_fall.p6
