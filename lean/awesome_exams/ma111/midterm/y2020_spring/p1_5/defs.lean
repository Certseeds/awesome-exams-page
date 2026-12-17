module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_5

@[expose] public section

/-- 域 `K` 上向量空间 `V` 上的对称双线性型构成的子空间：
`Sym(V) = {B : BilinForm K V | ∀ x y, B x y = B y x}`，
即 `LinearMap.BilinForm.IsSymm` 给出的对称双线性型全体。 -/
def SymForm (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (LinearMap.BilinForm K V) where
  carrier := {B | B.IsSymm}
  add_mem' := by
    intro B₁ B₂ h₁ h₂
    exact h₁.add h₂
  zero_mem' := LinearMap.BilinForm.isSymm_zero
  smul_mem' := by
    intro a B h
    exact h.smul a

end

end awesome_exams.ma111.midterm.y2020_spring.p1_5
