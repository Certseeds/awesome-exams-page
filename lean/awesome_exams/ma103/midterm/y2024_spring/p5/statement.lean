module

public import awesome_exams.ma103.midterm.y2024_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 第五大题

题面：设线性变换 `T : M₂(ℝ) → M₂(ℝ)` 为 `T(X) = X * A + A * X`，其中
`A = !![1, 1; 0, 2]`，有序基 `(v₁, v₂, v₃, v₄) = (E₁₁, E₁₂, E₂₁, E₂₂)`：

- (A) 求 `T` 在基 `(v₁, v₂, v₃, v₄)` 下的表示矩阵；
- (B) 求满足 `T(B) = 0` 的所有矩阵 `B`（答案：只有零矩阵 `B = 0`，唯一）；
- (C) 求满足 `T(C) = !![1, 2; 3, 4]` 的矩阵 `C`（答案：唯一解 `C₀`）。
-/

/-- (A) 表示矩阵为 `Mrep`：对任意 `X = !![a, b; c, d]`，`T(X)` 恰为坐标向量
`Mrep.mulVec ![a, b, c, d]` 按 `(E₁₁, E₁₂, E₂₁, E₂₂)` 重组得到的矩阵。 -/
abbrev p5_1_stmt : Prop :=
  ∀ a b c d : ℝ,
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let y : Fin 4 → ℝ := Mrep.mulVec ![a, b, c, d]
    Tmat X = !![y 0, y 1; y 2, y 3]

/-- (B) 满足 `T(B) = 0` 的矩阵只有零矩阵（充要条件 `Tmat B = 0 ↔ B = 0`，
既给出零矩阵解又说明无其他非零解）。 -/
abbrev p5_2_stmt : Prop :=
  ∀ B : Matrix (Fin 2) (Fin 2) ℝ, Tmat B = 0 ↔ B = 0

/-- (C) 满足 `T(C) = !![1, 2; 3, 4]` 的矩阵恰为唯一解 `C0 = !![0, 5/12; 1, 3/4]`。 -/
abbrev p5_3_stmt : Prop :=
  ∀ C : Matrix (Fin 2) (Fin 2) ℝ, Tmat C = !![1, 2; 3, 4] ↔ C = C0

/-- 第五大题总命题：`p5_1_stmt`、`p5_2_stmt`、`p5_3_stmt` 的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt ∧ p5_3_stmt

end

end awesome_exams.ma103.midterm.y2024_spring.p5
