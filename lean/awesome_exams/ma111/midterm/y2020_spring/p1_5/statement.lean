module

public import awesome_exams.ma111.midterm.y2020_spring.p1_5.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_5

@[expose] public section

/-- 第 1 题 (1-5)：设 `V` 是域 `K` 上 `n` 维向量空间，`Sym(V)` 是 `V` 上的对称双线性型
构成的向量空间（`SymForm K V`），则
$\dim \operatorname{Sym}(V) = \dfrac{n(n+1)}{2}$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ), Module.finrank K V = n →
      Module.finrank K (SymForm K V) = n * (n + 1) / 2

end

end awesome_exams.ma111.midterm.y2020_spring.p1_5
