module

public import awesome_exams.ma111.midterm.y2024_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p6

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 6 题：命题

题面：设 $k$ 为交换环，$M$ 是有限自由 $k$-模，带有同态 $\Delta : M \to M \otimes_k M$。
本文件将 6-1、6-2 分别形式化为 `p6_1_stmt` 与 `p6_2_stmt`，整题为 `p6_stmt`。

## 语义说明（详见 `defs.lean`）

- `p6_1_stmt`（6-1）：题面给定的 $\Delta$（`delta K`）满足**余结合性**
  （`IsCoassoc (delta K)`），对应 6-1 的交换图；注意其 twist 对称
  （cocommutative）并不成立。
- `p6_2_stmt`（6-2）：对任意交换环 $K$、任意有限自由 $K$-模 $M$（以有限基参数
  `_b : Module.Basis ι K M`、`[Fintype ι]` 编码；结论不依赖基的选取，等价于
  $M$ 有限自由；`_b` 前的下划线只为消除未使用变量警告，证明中可 `intro b`
  取用该基）及任意
  $\Delta : M \to M \otimes_K M$，$(M^*, \phi)$ 交换
  （`IsCommutativeConv Δ`：$\phi(f \otimes g) = \phi(g \otimes f)$ 对所有
  $f, g \in M^*$）当且仅当 $(M, \Delta)$ 是 **cocommutative**（twist 对称，
  `IsCocommutative Δ`：$\forall m,\ \tau(\Delta m) = \Delta m$）。
-/

/-- 第 6-1 题：对任意交换环 $K$，题面给定的
$\Delta : k^4 \to k^4 \otimes_k k^4$（`delta K`，由 $a \mapsto a \otimes a + b \otimes c$，
$b \mapsto a \otimes b + b \otimes d$，$c \mapsto c \otimes a + d \otimes c$，
$d \mapsto c \otimes b + d \otimes d$ 确定）满足**余结合性**
$(\Delta \otimes \mathrm{id}) \circ \Delta = (\mathrm{id} \otimes \Delta) \circ \Delta$
（`IsCoassoc (delta K)`），对应 6-1 的余结合交换图。 -/
abbrev p6_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [CommRing K], IsCoassoc (K := K) (delta K)

/-- 第 6-2 题：对任意交换环 $K$、任意有限指标类型 $\iota$（`[Fintype ι]`）、任意
$K$-模 $M$、$M$ 的任意有限基 `_b : Module.Basis ι K M`（即 $M$ 是有限自由
$K$-模；结论不依赖基的选取，故以全称参数 `_b` 给出；`_b` 前的下划线只为消除
未使用变量警告，证明中可 `intro b` 取用该基）及任意线性映射
$\Delta : M \to M \otimes_K M$，由 $\phi(f \otimes g)(m) = (f \otimes g)(\Delta(m))$
定义的 $(M^*, \phi)$ 是交换的（`IsCommutativeConv Δ`：对任意 $f, g \in M^*$ 有
$\phi(f \otimes g) = \phi(g \otimes f)$）当且仅当 $(M, \Delta)$ 是 twist 对称的
（`IsCocommutative Δ`：对任意 $m \in M$ 有 $\tau(\Delta m) = \Delta m$）。
这里 "cocommutative" 按标准对偶命题取 twist 对称含义，而非 6-1 图示的余结合性。 -/
abbrev p6_2_stmt.{u, v, w} : Prop :=
  ∀ (K : Type u) [CommRing K] (ι : Type w) [Fintype ι] [DecidableEq ι]
    (M : Type v) [AddCommGroup M] [Module K M]
    (_b : Module.Basis ι K M) (Δ : M →ₗ[K] TensorProduct K M M),
    IsCommutativeConv (K := K) (M := M) Δ ↔ IsCocommutative (K := K) (M := M) Δ

/-- 第 6 题整题：`p6_1_stmt`（6-1，余结合性）与 `p6_2_stmt`（6-2，交换性
$\iff$ twist 对称）的合取。 -/
abbrev p6_stmt.{u, v, w} : Prop :=
  p6_1_stmt.{u} ∧ p6_2_stmt.{u, v, w}

end

end awesome_exams.ma111.midterm.y2024_spring.p6
