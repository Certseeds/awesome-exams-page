module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p6

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 6 题：定义

题面：设 $\mathcal{N}$ 为 $n$ 维向量空间 $V$ 上的幂零变换，且 $N$ 在基
$v_1, v_2, \dots, v_n$ 下的矩阵为一个 Jordan 块。证明：

- 6-1：包含 $v_n$ 的 $\mathcal{N}$ 不变子空间就是 $V$ 本身；
- 6-2：任一非零 $\mathcal{N}$ 不变子空间都包含 $v_1$；
- 6-3：$V$ 不能分解成两个非零 $\mathcal{N}$ 不变子空间的直和；
- 6-4：子空间 $V_i = \operatorname{span}(v_1, \dots, v_i)$（$i = 1, 2, \dots, n$）
  且仅这些子空间为 $\mathcal{N}$ 不变子空间。

形式化约定：`K` 为任意域，`V` 为 `K`-向量空间。为避开 `Fin 0` 的空指标并统一处理
$V_0 = \{0\}$ 与 $V = V_{n+1}$ 两个边界，取 `n : ℕ` 使 $\dim_K V = n + 1$，基为
`b : Module.Basis (Fin (n + 1)) K V`；题面中的基向量 $v_j$（$1 \le j \le n + 1$）
对应 `b (j - 1)`，特别地题面维数为 `n + 1`，题面的 $v_n$ 对应 `b (Fin.last n)`
（即 `b n`）。标准 Jordan 块（特征值 0、上超对角线为 1）满足 $N v_1 = 0$、
$N v_j = v_{j-1}$（$j \ge 2$）；用 0 起指标写即 `N (b 0) = 0` 且
`∀ i : Fin n, N (b i.succ) = b i.castSucc`。该链式条件已蕴含 $N$ 幂零，故不再单列幂零假设。
-/

/-- `N` 不变子空间：子空间 `W` 在 `N` 下封闭，即 `N(W) ⊆ W`。 -/
def IsInvariant {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : Module.End K V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, N x ∈ W

/-- `N` 在基 `b` 下的矩阵为一个 Jordan 块（特征值 0 的标准 Jordan 块）：
`N b_0 = 0`，且对每个 `i : Fin n` 有 `N b_{i+1} = b_i`
（即沿基链 `b_n ↦ b_{n-1} ↦ ⋯ ↦ b_0 ↦ 0` 作用）。该条件蕴含 `N` 幂零。 -/
def IsSingleJordanBlock {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (N : Module.End K V) (b : Module.Basis (Fin (n + 1)) K V) : Prop :=
  N (b 0) = 0 ∧ ∀ i : Fin n, N (b i.succ) = b i.castSucc

/-- 前 `i` 个基向量张成的子空间
$\operatorname{span}(b_0, \dots, b_{i-1})$：`i = 0` 时为 $\bot$（即 $\{0\}$），
`i = n + 1` 时为 $\top$（即 $V$）。在维数记号 $\dim_K V = n + 1$ 下，
`i = 1, ..., n + 1` 对应题面列出的 $V_1, \dots, V_{\dim V}$（其中 `i = n + 1` 即全空间 $V$），
`i = 0` 补上题面漏写的零子空间 $V_0 = \{0\}$。 -/
noncomputable def spanPrefix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) K V) (i : ℕ) : Submodule K V :=
  Submodule.span K (b '' {j : Fin (n + 1) | (j : ℕ) < i})

end

end awesome_exams.ma111.midterm.y2022_spring.p6
