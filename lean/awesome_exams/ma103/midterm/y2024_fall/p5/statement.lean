module

public import awesome_exams.ma103.midterm.y2024_fall.p5.defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p5

@[expose] public section

/-!
# MA103 2024 秋期中 第五大题

子空间 `V = {x : ℝ³ | x₁ + x₂ + x₃ = 0}`，线性映射 `T(x) = (2x₁ - x₂, x₂ + x₃, x₁)`：

- (a) `(v₁, v₂) = ((-1,1,0), (-1,0,1))` 构成 `V` 的一组基；
- (b) `T` 在基 `(v₁, v₂)` 与标准基下的表示矩阵为 `matA5`；
- (c) 不存在 `v ∈ V` 使得 `T(v) = (3, 2, 1)`。
-/

/-- (a) `v1, v2` 线性无关且张成 `V`，即构成 `V` 的一组基。 -/
abbrev p5_a_stmt : Prop :=
  LinearIndependent ℝ (![v1, v2] : Fin 2 → (Fin 3 → ℝ)) ∧
    Submodule.span ℝ (Set.range ![v1, v2]) = V

/-- (b) `T` 的矩阵表示：`T(c₁ • v₁ + c₂ • v₂) = matA5 * (c₁, c₂)ᵀ`（标准坐标）。 -/
abbrev p5_b_stmt : Prop :=
  ∀ c₁ c₂ : ℝ, Tmap (c₁ • v1 + c₂ • v2) = matA5.mulVec ![c₁, c₂]

/-- (c) 对任意 `v ∈ V` 均有 `T(v) ≠ (3, 2, 1)`，即方程在 `V` 内无解。 -/
abbrev p5_c_stmt : Prop :=
  ∀ v : Fin 3 → ℝ, v 0 + v 1 + v 2 = 0 → Tmap v ≠ ![3, 2, 1]

end

end awesome_exams.ma103.midterm.y2024_fall.p5
