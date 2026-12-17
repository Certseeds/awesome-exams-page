module

public import awesome_exams.ma111.midterm.y2024_spring.p4.defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p4

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 4 题：命题

设 $k$ 为域，$a_0, \dots, a_{n-1} \in k$，$A$ 为题面给出的 $n \times n$ 矩阵
（`defs.lean` 中的 `matA K n a`：$A_{ij} = a_{j-i}$ 若 $i \le j$，否则 $0$）。
以下 `minpoly K (matA K n a)` 指矩阵 `matA K n a` 作为 $K$-代数
$M_n(K)$ 的元素的最小多项式，即 `minpoly K` 作用在矩阵上（而非特征多项式）；
对任意域 $K$ 成立，不假设特征。

- 4-1：若 $n \ge 2$ 且 $a_1 = 1$，则 $A$ 的最小多项式为 $(X - a_0)^n$。
- 4-2：若 $n \ge 3$ 且 $a_1 = 0$、$a_2 = 1$，则 $A$ 的最小多项式为
  $(X - a_0)^{\lceil n/2 \rceil} = (X - a_0)^{(n+1)/2}$。
- 4-3：一般情形的猜想公式：若 $r$ 是最小的满足 $a_r \neq 0$ 的下标 $r \ge 1$
  （即 $a_r \neq 0$ 且对所有 $1 \le i < r$ 有 $a_i = 0$），则最小多项式为
  $(X - a_0)^{\lceil n/r \rceil} = (X - a_0)^{(n+r-1)/r}$；
  若所有 $i \ge 1$ 的 $a_i$ 均为 $0$（此时 $A = a_0 I$），则最小多项式为 $X - a_0$。
- 4-4：证明上述一般公式（`p4_4_stmt`，把 4-3 的公式与 4-4 的证明合为一个命题：
  对所有满足“为最小非零下标”的 $r$，以及所有正下标系数全为零的情形，最小多项式
  分别为上述两式）。
-/

/-- 第 4 题 4-1：设 $K$ 为任意域，$n \ge 2$，`a : Fin n → K` 且 $a_1 = 1$
（`a ⟨1, _⟩ = 1`），则上三角 Toeplitz 矩阵 `matA K n a` 的最小多项式为
$(X - a_0)^n$，其中 $a_0 = a ⟨0, _⟩$。 -/
abbrev p4_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) (a : Fin n → K),
    a ⟨1, by omega⟩ = 1 →
    minpoly K (matA K n a) = (Polynomial.X - Polynomial.C (a ⟨0, by omega⟩)) ^ n

/-- 第 4 题 4-2：设 $K$ 为任意域，$n \ge 3$，`a : Fin n → K` 且 $a_1 = 0$、$a_2 = 1$，
则 `matA K n a` 的最小多项式为 $(X - a_0)^{\lceil n/2 \rceil}$
（这里 $\lceil n/2 \rceil$ 写作自然数除法 `(n + 1) / 2`）。 -/
abbrev p4_2_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (a : Fin n → K),
    a ⟨1, by omega⟩ = 0 → a ⟨2, by omega⟩ = 1 →
    minpoly K (matA K n a) =
      (Polynomial.X - Polynomial.C (a ⟨0, by omega⟩)) ^ ((n + 1) / 2)

/-- 第 4 题 4-3 与 4-4（一般猜想及其证明）：设 $K$ 为任意域，$n > 0$，
`a : Fin n → K`。记 $r$ 为最小的满足 $a_r \neq 0$ 的下标（$r \ge 1$），则
`matA K n a` 的最小多项式为 $(X - a_0)^{\lceil n/r \rceil}$，其中
$\lceil n/r \rceil = (n + r - 1) / r$（自然数除法）；若不存在这样的 $r$
（即所有正下标 $i \ge 1$ 的 $a_i$ 均为 $0$，此时 $A = a_0 I$），则最小多项式为
$X - a_0$。 -/
abbrev p4_4_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (hn : 0 < n) (a : Fin n → K),
    (∀ (r : ℕ) (hr : 0 < r) (hrn : r < n), a ⟨r, hrn⟩ ≠ 0 →
      (∀ i : Fin n, 0 < i.val → i.val < r → a i = 0) →
      minpoly K (matA K n a) =
        (Polynomial.X - Polynomial.C (a ⟨0, by omega⟩)) ^ ((n + r - 1) / r))
    ∧
    ((∀ i : Fin n, 0 < i.val → a i = 0) →
      minpoly K (matA K n a) = Polynomial.X - Polynomial.C (a ⟨0, by omega⟩))

/-- 第 4 题全部小问的合取：`p4_1_stmt`（4-1）、`p4_2_stmt`（4-2）与
`p4_4_stmt`（4-3 的猜想公式及 4-4 的证明）。 -/
abbrev p4_stmt.{u} : Prop :=
  p4_1_stmt.{u} ∧ p4_2_stmt.{u} ∧ p4_4_stmt.{u}

end

end awesome_exams.ma111.midterm.y2024_spring.p4
