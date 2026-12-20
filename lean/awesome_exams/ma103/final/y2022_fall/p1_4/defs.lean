module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_4

@[expose] public section

/-- 第 1-4 题向量 `α₁ = (1, 2, 3)ᵀ`。 -/
def alpha1 : Fin 3 → ℝ := ![(1 : ℝ), 2, 3]

/-- 第 1-4 题向量 `α₂ = (2, 1, 1)ᵀ`。 -/
def alpha2 : Fin 3 → ℝ := ![(2 : ℝ), 1, 1]

/-- 第 1-4 题向量 `β₁ = (2, 5, 9)ᵀ`。 -/
def beta1 : Fin 3 → ℝ := ![(2 : ℝ), 5, 9]

/-- 第 1-4 题向量 `β₂ = (1, 0, 1)ᵀ`。 -/
def beta2 : Fin 3 → ℝ := ![(1 : ℝ), 0, 1]

/-- 由 `α₁, α₂` 构成的族，用于张成 `span{α₁, α₂}`。 -/
def alphas : Fin 2 → (Fin 3 → ℝ) := ![alpha1, alpha2]

/-- 由 `β₁, β₂` 构成的族，用于张成 `span{β₁, β₂}`。 -/
def betas : Fin 2 → (Fin 3 → ℝ) := ![beta1, beta2]

/-- 选项 (A) 中的方向向量 `(1, 5, 8)ᵀ`。 -/
def vA : Fin 3 → ℝ := ![(1 : ℝ), 5, 8]

end

end awesome_exams.ma103.final.y2022_fall.p1_4
