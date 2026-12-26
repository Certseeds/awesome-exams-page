module

public import awesome_exams.ma103.final.y2021_fall.p1_e.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_e

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-e 题

题面：每个正规算子都是可对角化的。

判断与数域说明：题面未指定数域，分两种情形给出两个结论：
1. 若允许实内积空间，命题为假：`ℝ²` 上旋转 `90°` 的算子 `rot90` 满足
   `rot90† = rot90ᵀ = -rot90`，因而是正规算子（`rot90 * rot90† = 1 = rot90† * rot90`），
   但它在 `ℝ` 上没有特征值（特征多项式 `t² + 1` 无实根），故不可对角化（`p1_e_stmt`）。
2. 若限制在有限维复内积空间上，由复谱定理任意正规算子均可酉对角化，命题为真
   （`p1_e_complex_stmt`）。
-/

/-- 第 1-e 题的反例断言：存在正规算子不具有由特征向量组成的基（即不可对角化）。
具体取 `ℝ²` 上的 `rot90`。 -/
abbrev p1_e_stmt : Prop :=
  IsNormalOperator rot90 ∧
    ¬ ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ i : Fin 2, ∃ μ : ℝ, rot90 (b i) = μ • b i

/-- 第 1-e 题补充命题（复有限维情形）：有限维复内积空间上的任意正规算子都可（酉）对角化，
即存在由特征向量组成的标准正交基（从而特别存在由特征向量组成的基）。 -/
abbrev p1_e_complex_stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E),
    IsNormalOperator T →
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
        ∀ i : Fin (Module.finrank ℂ E), ∃ μ : ℂ, T (b i) = μ • b i

end

end awesome_exams.ma103.final.y2021_fall.p1_e
