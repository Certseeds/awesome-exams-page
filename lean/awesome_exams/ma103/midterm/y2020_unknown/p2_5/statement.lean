module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_5

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第二大题 (5)

设 `A = [[1, 1], [1, 0], [0, -1]]`，`b = [1, 2, 7]ᵀ`，求 `A x = b` 的最小二乘解 `x̂`。

由法方程 `Aᵀ A x̂ = Aᵀ b` 解得 `x̂ = (4, -5)ᵀ`。
命题直接采用最小二乘解的字面定义：对任意 `x`，`x̂` 的残差平方和不超过 `x` 的残差平方和。
-/

/-- 第二大题 (5)：`x̂ = ![4, -5]` 使残差平方和 `∑ i, (b i - (A *ᵥ x) i)^2` 达到全局最小。 -/
abbrev p2_5_stmt : Prop :=
  ∀ x : Fin 2 → ℝ,
    (∑ i : Fin 3, (vecB i - (matA *ᵥ xHat) i) ^ 2) ≤
      (∑ i : Fin 3, (vecB i - (matA *ᵥ x) i) ^ 2)

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_5
