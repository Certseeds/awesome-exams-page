module

public import awesome_exams.ma111.midterm.y2022_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p6

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 6 题：命题

题面：设 $\mathcal{N}$ 为 $n$ 维向量空间 $V$ 上的幂零变换，且 $N$ 在基
$v_1, v_2, \dots, v_n$ 下的矩阵为一个 Jordan 块。证明：

- 6-1：包含 $v_n$ 的 $\mathcal{N}$ 不变子空间就是 $V$ 本身；
- 6-2：任一非零 $\mathcal{N}$ 不变子空间都包含 $v_1$；
- 6-3：$V$ 不能分解成两个非零 $\mathcal{N}$ 不变子空间的直和；
- 6-4：子空间 $V_i = \operatorname{span}(v_1, \dots, v_i)$（$i = 1, 2, \dots, n$）
  且仅这些子空间为 $\mathcal{N}$ 不变子空间。

形式化约定同 `defs.lean`：`K` 为任意域，`V` 为 `K`-向量空间，`n : ℕ` 使
$\dim_K V = n + 1$，基 `b : Module.Basis (Fin (n + 1)) K V` 满足
`IsSingleJordanBlock N b`；题面的 $v_n$ 对应 `b (Fin.last n)`，题面的
$V_i = \operatorname{span}(v_1, \dots, v_i)$ 对应 `spanPrefix b i`。
6-4 额外计入题面漏写的零子空间 $V_0 = \{0\}$，故在 $\dim_K V = n + 1$ 的记号下指标范围为
`0 ≤ i ≤ n + 1`（其中 `i = 1, ..., n + 1` 对应题面的 $V_1, \dots, V_{\dim V}$，且 `i = n + 1` 即 $V$）。
-/

/-- 第 6-1 题：若 `W` 是 `N` 的不变子空间且包含基向量 $v_n$（即 `b (Fin.last n)`），
则 `W` 就是全空间 `V`。 -/
abbrev p6_1_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) K V) (N : Module.End K V),
    IsSingleJordanBlock N b →
      ∀ W : Submodule K V, IsInvariant N W → b (Fin.last n) ∈ W → W = ⊤

/-- 第 6-2 题：任一非零的 `N` 不变子空间都包含基向量 $v_1$（即 `b 0`）。 -/
abbrev p6_2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) K V) (N : Module.End K V),
    IsSingleJordanBlock N b →
      ∀ W : Submodule K V, IsInvariant N W → W ≠ ⊥ → b 0 ∈ W

/-- 第 6-3 题：`V` 不能分解为两个非零的 `N` 不变子空间的直和。这里
`IsCompl U W` 即 `U ⊓ W = ⊥` 且 `U ⊔ W = ⊤`（内直和 `V = U ⊕ W`），
`U ≠ ⊥`、`W ≠ ⊥` 表示两个子空间均非零。 -/
abbrev p6_3_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) K V) (N : Module.End K V),
    IsSingleJordanBlock N b →
      ¬ ∃ U W : Submodule K V,
        IsInvariant N U ∧ IsInvariant N W ∧ U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W

/-- 第 6-4 题：前缀子空间 `spanPrefix b i`（$i = 0, 1, \dots, n + 1$）均为
`N` 不变子空间，且 `N` 的不变子空间恰好只有这些。
在 $\dim_K V = n + 1$ 的记号下，`i = 1, ..., n + 1` 对应题面的 $V_1, \dots, V_{\dim V}$
（其中 `i = n + 1` 为全空间 $V$），`i = 0` 补上题面漏写的零子空间 $V_0 = \{0\}$。 -/
abbrev p6_4_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Module.Basis (Fin (n + 1)) K V) (N : Module.End K V),
    IsSingleJordanBlock N b →
      (∀ i : ℕ, i ≤ n + 1 → IsInvariant N (spanPrefix b i)) ∧
        (∀ W : Submodule K V, IsInvariant N W →
          ∃ i : ℕ, i ≤ n + 1 ∧ W = spanPrefix b i)

/-- 第 6 题（证明题）：6-1、6-2、6-3、6-4 的合取。 -/
abbrev p6_stmt.{u, v} : Prop :=
  p6_1_stmt.{u, v} ∧ p6_2_stmt.{u, v} ∧ p6_3_stmt.{u, v} ∧ p6_4_stmt.{u, v}

end

end awesome_exams.ma111.midterm.y2022_spring.p6
