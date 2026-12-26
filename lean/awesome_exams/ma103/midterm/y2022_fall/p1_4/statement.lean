module

public import awesome_exams.ma103.midterm.y2022_fall.p1_4.defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_4

@[expose] public section

/-!
# 2022 秋 线性代数 期中 选择题 1-(4)

题面：设 `a, b ∈ ℝ`，`V = {(x, y, z, w) ∈ ℝ⁴ | x + 2y + 3z + 4w = a + b + 1,
x - 2y + 4z - w = a - 2b - 5}`（原题 OCR 断行笔误已按坐标含义还原），
问 `a, b` 为何值时 `V` 是 `ℝ⁴` 的子空间。

正确选项为 (C)：`a = 1, b = -2`。
非齐次线性方程组的解集是线性子空间当且仅当常数项为零（等价于原点属于解集）：
`a + b + 1 = 0` 且 `a - 2b - 5 = 0`，唯一解即 `a = 1, b = -2`。
其余选项常数项不全为零，原点不在 `V` 中，故 `V` 不是子空间。
-/

/-- 1-(4) 题（正确选项 C）：`(a, b) = (1, -2)` 时 `V` 是 `ℝ⁴` 的子空间，
且若 `V(a, b)` 是子空间，则必有 `a = 1, b = -2`。 -/
abbrev p1_4_stmt : Prop :=
  (∃ W : Submodule ℝ (Fin 4 → ℝ), (↑W : Set (Fin 4 → ℝ)) = Vset 1 (-2)) ∧
    ∀ a b : ℝ,
      (∃ W : Submodule ℝ (Fin 4 → ℝ), (↑W : Set (Fin 4 → ℝ)) = Vset a b) →
        a = 1 ∧ b = -2

end

end awesome_exams.ma103.midterm.y2022_fall.p1_4
