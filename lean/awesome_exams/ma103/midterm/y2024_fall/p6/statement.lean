module

public import awesome_exams.ma103.midterm.y2024_fall.p6.defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p6

@[expose] public section

/-!
# MA103 2024 秋期中 第六大题

求与 `matA` 可交换的实矩阵空间 `U = {B | A * B = B * A}`：

- (a) `U` 是子空间（对零元、加法、标量乘法封闭；`U` 本身建模为 `Submodule`）；
- (b) `B1, B2, B3` 构成 `U` 的一组基；
- (c) `U` 的维数为 `3`。
-/

/-- (a) `U` 满足子空间的零元、加法与标量乘法封闭性质。 -/
abbrev p6_a_stmt : Prop :=
  0 ∈ U ∧
    ∀ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ, B₁ ∈ U → B₂ ∈ U →
      (B₁ + B₂ ∈ U ∧ ∀ c : ℝ, c • B₁ ∈ U)

/-- (b) `B1, B2, B3` 线性无关且张成 `U`，构成 `U` 的一组基。 -/
abbrev p6_b_stmt : Prop :=
  LinearIndependent ℝ (![B1, B2, B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) ∧
    Submodule.span ℝ (Set.range ![B1, B2, B3]) = U

/-- (c) `U` 的维数为 `3`。 -/
abbrev p6_c_stmt : Prop :=
  Module.finrank ℝ U = 3

end

end awesome_exams.ma103.midterm.y2024_fall.p6
