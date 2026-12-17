module

public import awesome_exams.ma111.midterm.y2020_spring.p8.defs
public import Mathlib.FieldTheory.Minpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p8

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 8 题（证明题）

题面：对每个 $A \in M_n(\mathbb{C})$，定义
$$C_A = \{B \in M_n(\mathbb{C}) \mid AB = BA\}.$$
（本题中允许承认前面小题的结果来用于后续问题的解答。）

- 8-1：证明 $C_A$ 是 $M_n(\mathbb{C})$ 的线性子空间。
- 8-2：假设 $A$ 的最小多项式次数为 $m$，证明 $\dim C_A > m$。
- 8-3：假设矩阵 $A' \in M_n(\mathbb{C})$ 和 $A$ 相似，证明存在一个可逆的线性变换
  $T : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ 满足 $T(C_A) = C_A$。
- 8-4：假设 $A$ 是 Jordan 块，求出 $\dim C_A$。
- 8-5：对一般情况，证明 $\dim C_A \geq n$。

**口径修正（依据答案）**：

- 8-2：题面写 $\dim C_A > m$，但答案明确指出严格不等式不恒成立：当 $A$ 是单个
  Jordan 块 $J_n(\lambda)$ 时 $C_A = \mathbb{C}[A]$（上三角 Toeplitz 矩阵），
  $\dim C_A = n = m$，故“$>$”应为“$\geq$”。本文件按答案的修正版
  `Module.finrank ℂ (CA A) ≥ (minpoly ℂ A).natDegree` 形式化。
- 8-3：题面字面写 $T(C_A) = C_A$，取 $T = \mathrm{id}$ 即平凡成立，并非本题意图。
  结合“$A'$ 与 $A$ 相似”，答案指出实质结论是 $T(C_A) = C_{A'}$，其中
  $A' = P^{-1} A P$、$T(X) = P^{-1} X P$。本文件按答案的实质结论形式化，只要求
  $T$ 是某个可逆线性变换（存在量词），对应答案中构造的共轭变换；不把题面字面的
  $T = \mathrm{id}$ 当作结论。

本题命题 `p8_1_stmt` 至 `p8_5_stmt` 依次对应 8-1 至 8-5；整题命题 `p8_stmt` 为五者的
合取。各小问独立陈述，不显式写出小问之间的依赖关系；证明时后问可引用前问已证结论。
`n = 0` 的退化情形见 `defs.lean` 说明：各命题在 `n = 0` 时仍为真，故均不对 `n` 作正性
假设。

各小问的数学思路（供证明参考）：

- 8-1：零矩阵与 $A$ 可交换；若 $AB = BA$、$AC = CA$，则
  $A(B + C) = (B + C)A$、$A(cB) = (cB)A$，故 $C_A$ 对加法与数乘封闭。
- 8-2：$I, A, \dots, A^{m-1}$ 线性无关（否则存在次数小于 $m$ 的非零多项式零化 $A$，
  与最小多项式次数为 $m$ 矛盾），且它们都与 $A$ 可交换，故张成 $C_A$ 的 $m$ 维子空间，
  $\dim C_A \geq m$。等号当且仅当 $C_A = \mathbb{C}[A]$，例如单个 Jordan 块；
  若某个特征值对应至少两个 Jordan 块，则严格大于 $m$。
- 8-3：设 $A' = P^{-1} A P$（$P$ 可逆），取 $T(X) = P^{-1} X P$，它是以
  $Y \mapsto P Y P^{-1}$ 为逆的线性变换，且
  $XA = AX \iff (P^{-1}XP)(P^{-1}AP) = (P^{-1}AP)(P^{-1}XP) \iff T(X)A' = A'T(X)$，
  故 $T(C_A) = C_{A'}$。（题面字面的 $T(C_A) = C_A$ 取 $T = \mathrm{id}$ 即可。）
- 8-4：$A = J_n(\lambda)$，$N = A - \lambda I$ 为严格上三角移位矩阵
  （$N_{i,i+1} = 1$）。$X \in C_A \iff XN = NX$ 逐项比较得
  $(XN)_{ij} = x_{i,j-1}$（$j \geq 2$，第一列为 $0$）与
  $(NX)_{ij} = x_{i+1,j}$（$i \leq n - 1$，最后一行为 $0$），于是
  $x_{i,j} = x_{i+1,j+1}$；沿对角线传递并结合边界条件得 $X$ 为上三角 Toeplitz
  矩阵，由 $c_0, \dots, c_{n-1}$ 共 $n$ 个参数决定。故 $\dim C_A = n$。
- 8-5：由 8-3 相似不变性，可将 $A$ 化为 Jordan 标准形
  $A = \operatorname{diag}(J_{n_1}(\lambda_1), \dots, J_{n_k}(\lambda_k))$，
  $\sum_i n_i = n$。对每个块取次数 $< n_i$ 的多项式 $p_i$，令
  $X = \operatorname{diag}(p_1(J_{n_1}(\lambda_1)), \dots, p_k(J_{n_k}(\lambda_k)))$，则
  $X \in C_A$；$p_i \mapsto p_i(J_{n_i}(\lambda_i))$ 为单射（由 8-4 的 Toeplitz 矩阵
  参数唯一性），故这些 $X$ 构成 $n$ 维子空间，$\dim C_A \geq n$。

注意：8-2 中的 $m$ 是 $A$ 的最小多项式 `minpoly ℂ A` 的次数
`(minpoly ℂ A).natDegree`；8-2、8-4、8-5 中的 `Module.finrank ℂ (CA A)` 即 $\dim C_A$，
`CA A` 为 `defs.lean` 中定义的 $C_A$ 子空间。
-/

/-- 第 8-1 题：对任意 $n$ 与 $A \in M_n(\mathbb{C})$，集合
$C_A = \{B \in M_n(\mathbb{C}) \mid AB = BA\}$ 是 $M_n(\mathbb{C})$ 的线性子空间，
即存在 `ℂ`-子空间 `S ≤ Matrix (Fin n) (Fin n) ℂ` 使 `(S : Set _) = CSet A`
（`CSet A` 即 $C_A$）。 -/
abbrev p8_1_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      (S : Set (Matrix (Fin n) (Fin n) ℂ)) = CSet A

/-- 第 8-2 题（按答案修正为 $\geq$）：设 $A \in M_n(\mathbb{C})$，$m$ 为 $A$ 的最小多项式
`minpoly ℂ A` 的次数（`(minpoly ℂ A).natDegree`），则
$\dim C_A = \text{Module.finrank}\ \mathbb{C}\ (CA\ A) \geq m$。

原题面写的是严格不等式 $\dim C_A > m$；答案指出该严格不等式不恒成立（单个 Jordan 块
$J_n(\lambda)$ 时 $C_A = \mathbb{C}[A]$，$\dim C_A = n = m$），正确结论是 $\geq m$。
本命题采用答案的修正版，不采用原题面的“$>$”。 -/
abbrev p8_2_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    Module.finrank ℂ (CA A) ≥ (minpoly ℂ A).natDegree

/-- 第 8-3 题（按答案实质结论）：设 $A, A' \in M_n(\mathbb{C})$ 相似，即
`AreSimilar A A'`（存在 $P$ 使 $A' = P^{-1} A P$，`IsUnit P.det`），则存在可逆的
`ℂ`-线性变换 $T : M_n(\mathbb{C}) \to M_n(\mathbb{C})$（`T : Matrix ... ≃ₗ[ℂ] Matrix ...`）
使 $T(C_A) = C_{A'}$，即集合像 `T '' (CA A : Set _) = (CA A' : Set _)`。

题面字面为 $T(C_A) = C_A$，取 $T = \mathrm{id}$ 即平凡成立；答案指出结合 $A'$ 与 $A$
相似，实质结论应为 $T(C_A) = C_{A'}$（答案取 $T(X) = P^{-1} X P$）。本命题采用
$T(C_A) = C_{A'}$，且 $T$ 只要求为可逆线性变换（存在量词），不限定为共轭形式。 -/
abbrev p8_3_stmt : Prop :=
  ∀ (n : ℕ) (A A' : Matrix (Fin n) (Fin n) ℂ),
    AreSimilar A A' →
      ∃ T : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        T '' (CA A : Set (Matrix (Fin n) (Fin n) ℂ)) =
          (CA A' : Set (Matrix (Fin n) (Fin n) ℂ))

/-- 第 8-4 题：设 $A = J_n(\lambda) = \text{jordanBlock}\ n\ \lambda$ 是 $n$ 阶 Jordan 块
（主对角线全为 $\lambda$、上超对角线全为 $1$），则
$\dim C_A = \text{Module.finrank}\ \mathbb{C}\ (CA\ (jordanBlock\ n\ \lambda)) = n$。

答案证明：$X \in C_A \iff XN = NX$（$N = A - \lambda I$ 为严格上三角移位矩阵）推出
$X$ 为上三角 Toeplitz 矩阵，由 $n$ 个自由参数 $c_0, \dots, c_{n-1}$ 决定，故维数为 $n$。
$n = 0$ 时等式为 $0 = 0$，仍成立。 -/
abbrev p8_4_stmt : Prop :=
  ∀ (n : ℕ) (lam : ℂ),
    Module.finrank ℂ (CA (jordanBlock n lam)) = n

/-- 第 8-5 题：对一般的 $A \in M_n(\mathbb{C})$，有
$\dim C_A = \text{Module.finrank}\ \mathbb{C}\ (CA\ A) \geq n$。

答案证明：由 8-3 相似不变性把 $A$ 化为 Jordan 标准形，在每个块 $J_{n_i}(\lambda_i)$ 上取
次数小于 $n_i$ 的多项式 $p_i$ 的取值 $p_i(J_{n_i}(\lambda_i))$，拼成分块对角矩阵，
构成 $C_A$ 的 $\sum_i n_i = n$ 维子空间，故 $\dim C_A \geq n$。$n = 0$ 时为 $0 \geq 0$，
仍成立。 -/
abbrev p8_5_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    Module.finrank ℂ (CA A) ≥ n

/-- 第 8 题整题命题：8-1 至 8-5 五个小问命题的合取，按题面顺序排列。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt ∧ p8_3_stmt ∧ p8_4_stmt ∧ p8_5_stmt

end

end awesome_exams.ma111.midterm.y2020_spring.p8
