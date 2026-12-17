module

public import awesome_exams.ma111.midterm.y2024_spring.p5.defs
public import Mathlib.LinearAlgebra.Dual.Basis

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p5

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 5 题：命题

题面：设 $k$ 为交换环，$M, N$ 为 $k$-模。记 $M^* = \operatorname{Hom}(M, k)$、
$M^{**} = \operatorname{Hom}(M^*, k)$。对 $m \in M$，令
$\mathrm{ev}_m : M^* \to k$，$f \mapsto f(m)$，并令 $l_M : M \to M^{**}$，
$m \mapsto \mathrm{ev}_m$；对 $f \in \operatorname{Hom}(M, N)$，令
$f^{**} \in \operatorname{Hom}(M^{**}, N^{**})$ 为 $f$ 的双重对偶。

本文件将两个小问分别形式化为 `p5_1_stmt` 与 `p5_2_stmt`，整题为 `p5_stmt`：
- `p5_1_stmt`（5-1）：对任意交换环 `K`、任意 `K`-模 `M, N` 及任意线性映射
  `f : M →ₗ[K] N`，作为 `M →ₗ[K] N**` 的元素有 $l_N \circ f = f^{**} \circ l_M$；
- `p5_2_stmt`（5-2）：设 `M` 有基 $b_1, \dots, b_d$
  （`b : Module.Basis (Fin d) K M`），$b_1^*, \dots, b_d^*$ 为其对偶基
  （`b.dualBasis`，即 `Module.Basis.dualBasis`），$b_1^{**}, \dots, b_d^{**}$
  为对偶基的对偶基（`b.dualBasis.dualBasis`），则对每个 $i$ 有
  $l_M(b_i) = b_i^{**}$。
-/

/-- 第 5-1 题：对任意交换环 `K`、任意 `K`-模 `M, N` 及任意 `K`-线性映射
`f : M →ₗ[K] N`，作为 `M →ₗ[K] N**` 的线性映射有
$l_N \circ f = f^{**} \circ l_M$；即对任意 $m \in M$ 与 $\psi \in N^*$ 有
$\psi(f(m)) = (f^{**}(l_M(m)))(\psi)$。 -/
abbrev p5_1_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] (M : Type v) [AddCommGroup M] [Module K M]
    (N : Type v) [AddCommGroup N] [Module K N] (f : M →ₗ[K] N),
    (lM (K := K) (M := N)).comp f = (doubleDual f).comp (lM (K := K) (M := M))

/-- 第 5-2 题：设 `M` 有基 $b_1, \dots, b_d$（`b : Module.Basis (Fin d) K M`），
$b_1^*, \dots, b_d^*$ 为其对偶基（`b.dualBasis`），
$b_1^{**}, \dots, b_d^{**}$ 为对偶基的对偶基（`b.dualBasis.dualBasis`），
则对每个 $i$ 有 $l_M(b_i) = b_i^{**}$。 -/
abbrev p5_2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [CommRing K] (M : Type v) [AddCommGroup M] [Module K M]
    (d : ℕ) (b : Module.Basis (Fin d) K M) (i : Fin d),
    lM (K := K) (M := M) (b i) = b.dualBasis.dualBasis i

/-- 第 5 题整题：5-1 与 5-2 均成立。 -/
abbrev p5_stmt.{u, v} : Prop :=
  p5_1_stmt.{u, v} ∧ p5_2_stmt.{u, v}

end

end awesome_exams.ma111.midterm.y2024_spring.p5
