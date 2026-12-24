module

public import awesome_exams.ma111.midterm.y2020_spring.p2_5.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_5

@[expose] public section

/-- 第 2 题 (2-5)（判断题，答案“错”）：

原题：设 `V` 是 `n` 维复向量空间（`n ≥ 2`），`𝒜 ∈ End(V)`，如果
`ker(𝒜^{n-1}) = ker(𝒜^n)`，则 `𝒜` 一定是可逆变换。

**形式化含义**：题目的断言是“对任意有限维复向量空间 `V`、任意 `n ≥ 2` 且
`dim_ℂ V = n`、任意线性变换 `A ∈ End(V)`，只要 `ker(A^{n-1}) = ker(A^n)`，
就有 `A` 可逆”。该断言为假，故本命题断言此全称断言不成立（即存在反例）。

这里 `A ^ (n - 1)`、`A ^ n` 是线性变换在复合乘法下的幂；`IsInvertible A` 在
`defs.lean` 中定义为 `IsUnit A`（线性变换可逆，有限维时等价于双射或核为零）。
由于前提 `2 ≤ n`，`n - 1` 为通常的自然数减法，不会出现 `0 - 1` 的截断情形。 -/
abbrev p2_5_stmt : Prop :=
  ¬ (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n : ℕ),
      2 ≤ n → Module.finrank ℂ V = n → ∀ A : Module.End ℂ V,
        LinearMap.ker (A ^ (n - 1)) = LinearMap.ker (A ^ n) → IsInvertible A)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_5
