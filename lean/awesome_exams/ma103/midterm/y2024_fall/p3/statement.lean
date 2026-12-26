module

public import awesome_exams.ma103.midterm.y2024_fall.p3.defs
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p3

@[expose] public section

/-!
# MA103 2024 秋期中 第三大题

矩阵方程 `X - X*A² - A*X + A*X*A² = I`，其中 `A = !![0, 1, 0; 1, 0, -1; 0, 1, 0]`。

- (a) 计算 `I - A` 与 `I - A²`；
- (b) 求所有满足方程的 `X`。注意原方程左端等于 `(1 - A) * X * (1 - A²)`，
  而 `det (1 - A) = 1`、`det (1 - A²) = 1` 均可逆，故解唯一。
  （答案稿 `(1,1)` 处模糊笔迹猜测 `1 or maybe 3`，精确结果为 `3`。）
-/

/-- (a) `I - A` 与 `I - A²` 的计算结果。 -/
abbrev p3_a_stmt : Prop :=
  (1 - matA = !![1, -1, 0; -1, 1, 1; 0, -1, 1]) ∧
    (1 - matA ^ 2 = !![0, 0, 1; 0, 1, 0; -1, 0, 2])

/-- (b) 矩阵方程成立当且仅当 `X = matX0`（解的存在唯一性）。 -/
abbrev p3_b_stmt : Prop :=
  ∀ matX : Matrix (Fin 3) (Fin 3) ℝ,
    (matX - matX * matA ^ 2 - matA * matX + matA * matX * matA ^ 2 = 1) ↔
      matX = matX0

end

end awesome_exams.ma103.midterm.y2024_fall.p3
