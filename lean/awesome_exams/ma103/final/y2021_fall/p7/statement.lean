module

public import awesome_exams.ma103.final.y2021_fall.p7.defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p7

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 7 题

设 `V` 是有限维实内积空间，`f : V → V` 是刚性运动（`∀ x y, ‖f x - f y‖ = ‖x - y‖`），
平移 `g` 定义为 `g(v) = v + v₀`。求证 `f` 可唯一分解为 `f = g ∘ T`，其中 `T` 是 `V` 上
的（线性）等距变换、`g` 是平移。

这里 `T` 取为 `LinearIsometryEquiv`（`V ≃ₗᵢ[ℝ] V`）；由于有限维，线性等距即正交变换。
`f = g ∘ T` 等价于存在 `v₀` 使 `f(v) = T(v) + v₀`。
-/

/-- 第 7 题：有限维实内积空间上的刚性运动可唯一分解为一个线性等距与一个平移的复合。 -/
abbrev p7_stmt : Prop :=
  ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V → V),
    IsRigidMotion f →
      ∃ (T : V ≃ₗᵢ[ℝ] V) (g : V → V),
        IsTranslation g ∧ f = g ∘ T ∧
          ∀ (T' : V ≃ₗᵢ[ℝ] V) (g' : V → V),
            IsTranslation g' → f = g' ∘ T' → T' = T ∧ g' = g

end

end awesome_exams.ma103.final.y2021_fall.p7
