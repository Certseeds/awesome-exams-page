module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p6

@[expose] public section

/-!
# MA103 2025 春期中 第六大题：定义

按题面表格字面数据建模 Hooke 定律 `y = c * x + d` 的最小二乘拟合。
四个数据点 `(x, y)` 依次为 `(3.5, 1.0)`、`(4.0, 2.2)`、`(4.5, 2.8)`、`(2.0, 4.3)`，
即精确分数 `x = (7/2, 4, 9/2, 2)`、`y = (1, 11/5, 14/5, 43/10)`。
-/

/-- 四个样本的长度 `x`。 -/
noncomputable def vecX : Fin 4 → ℝ :=
  ![7 / 2, 4, 9 / 2, 2]

/-- 四个样本的力 `y`。 -/
noncomputable def vecY : Fin 4 → ℝ :=
  ![1, 11 / 5, 14 / 5, 43 / 10]

/-- 残差平方和 `S(c, d) = Σᵢ (c * xᵢ + d - yᵢ)²`。 -/
noncomputable def S (c d : ℝ) : ℝ :=
  (c * vecX 0 + d - vecY 0) ^ 2 +
    (c * vecX 1 + d - vecY 1) ^ 2 +
    (c * vecX 2 + d - vecY 2) ^ 2 +
    (c * vecX 3 + d - vecY 3) ^ 2

end

end awesome_exams.ma103.midterm.y2025_spring.p6
