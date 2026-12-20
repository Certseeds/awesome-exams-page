module

public import awesome_exams.ma103.final.y2022_fall.p1_4.defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_4

@[expose] public section

/-!
# 2022 秋 线性代数 期末 选择题 1-4

给定 `α₁ = (1,2,3)ᵀ`、`α₂ = (2,1,1)ᵀ`、`β₁ = (2,5,9)ᵀ`、`β₂ = (1,0,1)ᵀ`。
若向量 `γ` 同时可写成 `α₁, α₂` 的线性组合与 `β₁, β₂` 的线性组合，则
`γ` 属于两个张成空间的交。计算得交空间是一维的，由 `(1,5,8)ᵀ` 张成，
即选项 (A) `k(1,5,8)ᵀ, k ∈ ℝ`。

题面中 “`r` has the form” 的 `r` 按上下文是 `γ` 的笔误。
其余选项的向量不在交空间中：
- (B) `(3,5,10)ᵀ` 不在 `span{α₁, α₂}` 中；
- (C) `(-1,1,2)ᵀ` 不满足 `β` 空间的约束 `7y - 5z + 5x = 0`；
- (D) `(3,3,4)ᵀ` 也不在 `β` 空间的平面上。
-/

/-- 1-4 题：实向量 `γ ∈ ℝ³` 同时属于 `span{α₁, α₂}` 与 `span{β₁, β₂}`
当且仅当 `γ = k · (1, 5, 8)` 对某个 `k : ℝ`。 -/
abbrev p1_4_stmt : Prop :=
  ∀ γ : Fin 3 → ℝ,
    (γ ∈ Submodule.span ℝ (Set.range alphas) ∧
        γ ∈ Submodule.span ℝ (Set.range betas)) ↔
      ∃ k : ℝ, γ = k • vA

end

end awesome_exams.ma103.final.y2022_fall.p1_4
