module

public import Mathlib.LinearAlgebra.Dual.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p5

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 5 题：定义

题面：设 $k$ 为交换环。对 $k$-模 $M$ 与 $m \in M$，定义
$\mathrm{ev}_m : M^* \to k$，$f \mapsto f(m)$，其中 $M^* = \operatorname{Hom}(M, k)$；
并令 $l_M : M \to M^{**}$，$m \mapsto \mathrm{ev}_m$。
对 $f \in \operatorname{Hom}(M, N)$，令 $f^{**} \in \operatorname{Hom}(M^{**}, N^{**})$
为 $f$ 的双重对偶，其中 $f^* : N^* \to M^*$，$g \mapsto g \circ f$。

本文件抽取题面中的记号：
- `lM`：自然映射 $l_M : M \to M^{**}$，$m \mapsto \mathrm{ev}_m$
  （Mathlib 的 `Module.Dual.eval`）；
- `doubleDual`：$f^{**} : M^{**} \to N^{**}$（Mathlib 的 `f.dualMap.dualMap`）。

对 $m \in M$、$\varphi \in M^*$ 有 `lM m φ = φ m`（`Module.Dual.eval_apply`）；
对 $\Phi \in M^{**}$、$\psi \in N^*$ 有
`(doubleDual f Φ) ψ = Φ (ψ ∘ f)`（`LinearMap.dualMap_apply`）。
其中 `K` 为任意交换环，`M, N` 为任意 `K`-模（不要求有限维）。
-/

/-- 第 5 题中的自然映射 $l_M : M \to M^{**}$，$m \mapsto \mathrm{ev}_m$；
即 `Module.Dual.eval K M`。`K` 为任意交换环，`M` 为任意 `K`-模（不要求有限维）。 -/
abbrev lM.{u, v} {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M] [Module K M] :
    M →ₗ[K] Module.Dual K (Module.Dual K M) :=
  Module.Dual.eval K M

/-- 第 5 题中的双重对偶 $f^{**} : M^{**} \to N^{**}$，
$\Phi \mapsto (\psi \mapsto \Phi(\psi \circ f))$；即 `f.dualMap.dualMap`，
其中 `f.dualMap : N^* →ₗ[K] M^*`，$g \mapsto g \circ f$。
`K` 为任意交换环，`M, N` 为任意 `K`-模（不要求有限维）。 -/
def doubleDual.{u, v, w} {K : Type u} {M : Type v} {N : Type w}
    [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) :
    Module.Dual K (Module.Dual K M) →ₗ[K] Module.Dual K (Module.Dual K N) :=
  f.dualMap.dualMap

end

end awesome_exams.ma111.midterm.y2024_spring.p5
