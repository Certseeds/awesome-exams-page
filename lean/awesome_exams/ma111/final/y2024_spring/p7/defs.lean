module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Semisimple

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p7

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-!
# 2024 春 高等代数 II 期末 第 7 题：定义

题面：`M` 为代数闭域 `k` 上有限 `k`-模，`g := End(M)`。对每个 `x ∈ g`，令
`x = x_s + x_n` 为其在 `g` 中的（唯一）Jordan–Chevalley 分解；对每个 `x ∈ g`，
`ad x : g → g` 为 `y ↦ [x,y]`，其中 `[x,y] := xy - yx`。

本文件定义：
- `ad x : g →ₗ[K] g`：`x` 的伴随作用 `y ↦ x * y - y * x`（用 `LieAlgebra.ad`，
  其三角括号为 `xy - yx`）；
- `IsJC x s n`：`s` 是 `x` 的半单部分、`n` 是 `x` 的幂零部分（`x = s + n`、
  `s` semisimple、`n` nilpotent、`s,n` 交换）。
-/

/-- `ad x : g →ₗ[K] g`，其中 `g = Module.End K M`，定义为 `y ↦ x * y - y * x`
（Mathlib 的 `LieAlgebra.ad` 在结合环 `End(M)` 上取交换子括号）。 -/
noncomputable def ad.{u, v} {K : Type u} [Field K] {M : Type v} [AddCommGroup M]
    [Module K M] (x : Module.End K M) :
    Module.End K M →ₗ[K] Module.End K M :=
  LieAlgebra.ad K (Module.End K M) x

/-- `IsJC x s n`：`s`、`n` 分别是 `x` 的 Jordan–Chevalley 半单部分和幂零部分：
`x = s + n`，`s` semisimple，`n` nilpotent，且 `s` 与 `n` 交换。 -/
def IsJC.{u, v} {K : Type u} [Field K] {M : Type v} [AddCommGroup M] [Module K M]
    (x s n : Module.End K M) : Prop :=
  x = s + n ∧ s.IsSemisimple ∧ IsNilpotent n ∧ Commute s n

end

end awesome_exams.ma111.final.y2024_spring.p7
