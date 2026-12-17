module

public import awesome_exams.ma111.midterm.y2024_spring.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p2

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 2 题：命题

原题：设 `A, B` 是某个 `k`-模 `X` 的子模，证明
$$
\frac{A + B}{B} \cong \frac{A}{A \cap B}.
$$

形式化：对任意环 `K`、任意 `K`-模 `X`（不要求有限维）及任意子模
`A B : Submodule K X`，存在 `K`-线性同构 `(A ⊔ B)/B ≃ₗ[K] A/(A ⊓ B)`。
其中 `supQuot A B = ↥(A ⊔ B) ⧸ Submodule.comap (A ⊔ B).subtype B`，
`infQuot A B = ↥A ⧸ Submodule.comap A.subtype (A ⊓ B)`。
-/

/-- 第 2 题（第二同构定理）：对任意环 `K`、任意 `K`-模 `X` 及子模
`A B : Submodule K X`，商模 `(A ⊔ B)/B` 与 `A/(A ⊓ B)` 同构；
`Nonempty` 表示这两个商模之间存在 `K`-线性同构。 -/
abbrev p2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Ring K] (X : Type v) [AddCommGroup X] [Module K X]
    (A B : Submodule K X), Nonempty (supQuot A B ≃ₗ[K] infQuot A B)

end

end awesome_exams.ma111.midterm.y2024_spring.p2
