module

public import awesome_exams.ma103.midterm.y2023_fall.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p5

@[expose] public section

/-!
# MA103 2023 秋期中 第五大题

题面：给定 `A = !![1, 0; 0, -1]`、`B = !![0, 1; 0, 0]`、`C = !![0, 0; 1, 0]`，
定义映射 `T : M₂(ℝ) → ℝ³` 为
`T(X) = (tr(AᵀX), tr(BᵀX), tr(CᵀX))`。

- (A) 证明 `T` 是线性映射；
- (B) 求 `T` 在基 `v₁ = !![1,0;0,0]`、`v₂ = !![0,0;0,1]`、`v₃ = !![0,1;1,0]`、
  `v₄ = !![0,1;-1,0]` 与 `ℝ³` 标准基下的矩阵表示；
- (C) 判断是否存在 `X` 使 `T(X) = (1, -2, 1)`，若存在写出一组解。
-/

/-- (A) `T` 满足线性性：`T(c • X + Y) = c • T X + T Y`
（`Tmap` 亦直接定义为线性映射）。 -/
abbrev p5_1_stmt : Prop :=
  ∀ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
    Tvec (c • X + Y) = c • Tvec X + Tvec Y

/-- (B) 表示矩阵 `Mrep` 的第 `j` 列（在标准基下的坐标）等于 `T(v_j)`。 -/
abbrev p5_2_stmt : Prop :=
  ∀ j : Fin 4, Tvec (vs j) = fun i : Fin 3 => Mrep i j

/-- (C) 存在解，且具体矩阵 `X0 = !![1/2, -2; 1, -1/2]` 满足 `T(X0) = (1, -2, 1)`。 -/
abbrev p5_3_stmt : Prop :=
  Tvec X0 = ![1, -2, 1]

end

end awesome_exams.ma103.midterm.y2023_fall.p5
