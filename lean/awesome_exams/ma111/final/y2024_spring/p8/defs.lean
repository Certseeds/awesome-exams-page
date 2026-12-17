module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p8

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 8 题：定义

题面（$k = \mathbb{C}$，$d \geq 1$，$C_0, \dots, C_{d-1} \in \mathbb{C}$）：
设
$$
p := x^d + C_{d-1} x^{d-1} + \cdots + C_1 x + C_0,
$$
并设 $p = (x - \lambda_1)^{d_1} \cdots (x - \lambda_t)^{d_t}$，
其中 $\lambda_1, \dots, \lambda_t \in \mathbb{C}$ 互不相同。
$p$ 的友矩阵（companion matrix）为
$$
C :=
\begin{bmatrix}
0 & 0 & \cdots & 0 & -C_0 \\
1 & 0 & \cdots & 0 & -C_1 \\
0 & 1 & \cdots & 0 & -C_2 \\
\vdots & \vdots & \ddots & 0 & \vdots \\
0 & 0 & \cdots & 1 & -C_{d-1}
\end{bmatrix}_{d \times d}.
$$

本文件把题面涉及的对象形式化如下（下标均取 `Fin d`，系数 `c : Fin d → ℂ`，
`c i = C_i`）：

- `comp d c`：$d \times d$ 友矩阵 $C$，即
  $C_{i,j} = -C_i$（$j = d-1$）、$1$（$i = j+1$）、否则 $0$；
- `polyP d c`：题面定义的多项式
  $p = x^d + \sum_{i=0}^{d-1} C_i x^i$（首一，次数恰为 $d$）；
- `fibRec a b`：8-2 中的递推数列 $f_0 = 0$、$f_1 = 1$、
  $f_{n+2} = a f_{n+1} + b f_n$（$a, b \in \mathbb{C}$，$n : \mathbb{N}$）；
- `J2 lam`、`Jdistinct lam mu`：8-1 中 $2 \times 2$ Jordan 型
  $\begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$ 与
  $\begin{pmatrix} \lambda & 0 \\ 0 & \mu \end{pmatrix}$；
- `Pdouble lam`、`Pdistinct c1 lam mu`：8-1 中把 `comp 2 ![c0, c1]` 化为上述
  Jordan 型的显式相似变换矩阵 $P$，满足 $C = P J P^{-1}$；
- `jordanBlock m lam`：$m \times m$ Jordan 块 $J_m(\lambda)$（对角元为 $\lambda$、
  上超对角元为 $1$、其余为 $0$）；
- `jordanForm t d lam`：8-4 中 $C$ 的 Jordan 标准形，按
  $\lambda_1, \dots, \lambda_t$ 的顺序排列为分块对角矩阵
  $J_{d_1}(\lambda_1) \oplus \cdots \oplus J_{d_t}(\lambda_t)$。实现上用
  `Matrix.blockDiagonal'` 在 `Σ i, Fin (d i)` 型下标上构造分块对角矩阵，再沿
  `finSigmaFinEquiv : ((i : Fin t) × Fin (d i)) ≃ Fin (∑ i, d i)` 重标号
  （`Matrix.reindex`）到 `Fin (∑ i, d i)` 上。注意这里 `t` 为互异特征值的个数，
  `d i` 为各特征值的重数，`∑ i, d i` 即多项式的次数 $D$。

关于命名：Lean 4 中 `λ` 是保留的 lambda 记号，不能作变量名，故本文件用 `lam`
表示题面中的 $\lambda$，用 `mu` 表示 $\mu$。
-/

/-- 友矩阵 `comp d c`（`c i = C_i`）：第 `(i, j)` 元为 `-C_i`（当 `j = d - 1`）、
`1`（当 `i = j + 1`）、否则 `0`。 -/
def comp (d : ℕ) (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if j.val = d - 1 then -c i else if i.val = j.val + 1 then 1 else 0

/-- 题面定义的多项式 $p = x^d + \sum_{i < d} C_i x^i$，其中 `c i = C_i`。 -/
noncomputable def polyP (d : ℕ) (c : Fin d → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.val)

/-- 8-1 中重根情形的 Jordan 块
$\begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$。 -/
def J2 (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![lam, 1; 0, lam]

/-- 8-1 中重根情形的显式相似变换矩阵
$P = \begin{pmatrix} -\lambda & 1 \\ 1 & 0 \end{pmatrix}$，其行列式为 $-1$。 -/
def Pdouble (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![ -lam, 1; 1, 0]

/-- 8-1 中两个互异根情形的 Jordan 型
$\begin{pmatrix} \lambda & 0 \\ 0 & \mu \end{pmatrix}$。 -/
def Jdistinct (lam mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![lam, 0; 0, mu]

/-- 8-1 中两个互异根情形的显式相似变换矩阵
$P = \begin{pmatrix} \lambda + c_1 & \mu + c_1 \\ 1 & 1 \end{pmatrix}$，
其行列式为 $\lambda - \mu \neq 0$。 -/
def Pdistinct (c1 lam mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![lam + c1, mu + c1; 1, 1]

/-- 8-2 中的递推数列：$f_0 = 0$、$f_1 = 1$、$f_{n+2} = a f_{n+1} + b f_n$。 -/
def fibRec (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * fibRec a b (n + 1) + b * fibRec a b n

/-- $m \times m$ Jordan 块 $J_m(\lambda)$：对角元为 $\lambda$、上超对角元为 $1$
（即第 `(i, i + 1)` 元为 `1`）、其余为 $0$。 -/
def jordanBlock (m : ℕ) (lam : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i = j then lam else if i.val + 1 = j.val then 1 else 0

/-- 8-4 中 $C$ 的 Jordan 标准形：分块对角矩阵
$J_{d_1}(\lambda_1) \oplus \cdots \oplus J_{d_t}(\lambda_t)$，
块的下标取 `Σ i, Fin (d i)`（`Matrix.blockDiagonal'`），再沿
`finSigmaFinEquiv : ((i : Fin t) × Fin (d i)) ≃ Fin (∑ i, d i)` 重标号到
`Fin (∑ i, d i)`。每个互异特征值恰对应一个大小为 `d i` 的块。 -/
noncomputable def jordanForm (t : ℕ) (d : Fin t → ℕ) (lam : Fin t → ℂ) :
    Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) ℂ :=
  Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
    (Matrix.blockDiagonal' (fun i : Fin t => jordanBlock (d i) (lam i)))

end

end awesome_exams.ma111.final.y2024_spring.p8
