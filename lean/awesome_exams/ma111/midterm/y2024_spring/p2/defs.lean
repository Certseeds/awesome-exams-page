module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Quotient.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p2

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 2 题：定义

题面：设 `A, B` 是某个 `k`-模 `X` 的子模，证明
$$
\frac{A + B}{B} \cong \frac{A}{A \cap B}.
$$

本文件给出左右两个商模的记号。按 Mathlib 的约定，子模在商模中作为其所在模的对象
（子类型 `↥A`）出现，而“对子模取商”的除子需写成包含映射 `subtype` 下的原像
`Submodule.comap`：

- `supQuot A B`：商模 $(A + B)/B$，即子模 `A ⊔ B`（视作 `Type` 对象）对
  `B` 沿包含映射 `(A ⊔ B).subtype : ↥(A ⊔ B) →ₗ[K] X` 的原像
  `Submodule.comap (A ⊔ B).subtype B` 的商；
- `infQuot A B`：商模 $A/(A \cap B)$，即子模 `A` 对 `A ⊓ B` 沿包含映射
  `A.subtype : ↥A →ₗ[K] X` 的原像 `Submodule.comap A.subtype (A ⊓ B)` 的商。

其中 `K` 为任意环，`X` 为任意 `K`-模（不要求有限维）。
-/

/-- 商模 $(A + B)/B$：子模 `A ⊔ B` 对 `B` 沿包含映射的原像的商。
`K` 为任意环，`X` 为任意 `K`-模（不要求有限维）。 -/
abbrev supQuot.{u, v} {K : Type u} [Ring K] {X : Type v} [AddCommGroup X] [Module K X]
    (A B : Submodule K X) : Type v :=
  ↥(A ⊔ B) ⧸ Submodule.comap (A ⊔ B).subtype B

/-- 商模 $A/(A \cap B)$：子模 `A` 对 `A ⊓ B` 沿包含映射的原像的商。
`K` 为任意环，`X` 为任意 `K`-模（不要求有限维）。 -/
abbrev infQuot.{u, v} {K : Type u} [Ring K] {X : Type v} [AddCommGroup X] [Module K X]
    (A B : Submodule K X) : Type v :=
  ↥A ⧸ Submodule.comap A.subtype (A ⊓ B)

end

end awesome_exams.ma111.midterm.y2024_spring.p2
