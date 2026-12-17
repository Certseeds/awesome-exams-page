module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p3

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 3 题：定义

题面：在 $M_n(k)$ 上定义等价关系 $\sim$：$A \sim B$ 当且仅当存在可逆
$S \in M_n(k)$ 使 $B = S^{\mathsf T} A S$（即 $A$ 与 $B$ 合同）。
- 3-1：求 $k = \mathbb{C}$、$n = 2$ 时 $M_n(k)/\sim$ 的一组完全代表元；
- 3-2：求 $k = \mathbb{R}$、$n = 2$ 时 $M_n(k)/\sim$ 的一组完全代表元。

## 分类结构与代表元集

对任意 $A \in M_2(k)$（$k = \mathbb{C}$ 或 $\mathbb{R}$），唯一分解为对称与斜对称两部分
$$
A = S + c J,\qquad S = \frac{A + A^{\mathsf T}}{2},\qquad
J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix},\qquad c = \frac{A_{01} - A_{10}}{2}.
$$
在合同变换 $A \mapsto P^{\mathsf T} A P$（$\det P \neq 0$）下，对称部分变为
$P^{\mathsf T} S P$，而 $P^{\mathsf T} J P = (\det P) J$，故 $c \mapsto (\det P)\, c$。
由此按 $c = 0$、$c \neq 0 \land S = 0$、$c \neq 0 \land S \neq 0$ 分三种情形：

1. $c = 0$（$A$ 对称）：归结为 $2 \times 2$ 对称矩阵合同分类（$\mathbb{C}$ 上 3 类，
   $\mathbb{R}$ 上 6 类）；
2. $c \neq 0$ 且 $S = 0$：用 $\operatorname{diag}(c^{-1}, 1)$ 化为 $J$（1 类）；
3. $c \neq 0$ 且 $S \neq 0$：先用 $\operatorname{diag}(c^{-1}, 1)$ 将 $c$ 归一到 $1$，
   剩余群为 $\operatorname{SL}_2(k)$，不变量为 $\rho = \det S / c^2$：
   - $k = \mathbb{C}$：$\operatorname{SL}_2(\mathbb{C})$ 可将任意非零对称矩阵 $S_1$ 合同对角化为
     $\operatorname{diag}(1, \rho)$，给出单参数族
     $\begin{pmatrix} 1 & 1 \\ -1 & \rho \end{pmatrix}$（$\rho \in \mathbb{C}$）；
   - $k = \mathbb{R}$：若 $\exists v,\, v^{\mathsf T} S v > 0$，可化为
     $\begin{pmatrix} 1 & 1 \\ -1 & \rho \end{pmatrix}$（$\rho \in \mathbb{R}$）；
     若 $S$ 半负定且非零（$\forall v,\, v^{\mathsf T} S v \le 0$），可化为
     $\begin{pmatrix} -1 & 1 \\ -1 & -\rho \end{pmatrix}$（$\rho \ge 0$）。
-/

/-- `Congruent A B`：$A$ 与 $B$ 合同，即题面中的 $A \sim B$：存在可逆
$S \in M_2(K)$（`IsUnit S.det`，域上等价于 `S.det ≠ 0`）使
$B = S^{\mathsf T} A S$（`B = Sᵀ * A * S`）。 -/
def Congruent {K : Type} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ S : Matrix (Fin 2) (Fin 2) K, IsUnit S.det ∧ B = Sᵀ * A * S

/-- `diag2 K a b`：域 $K$ 上的 $2 \times 2$ 对角矩阵
$\operatorname{diag}(a, b) = \begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$。 -/
def diag2 (K : Type) [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, 0; 0, b]

/-- 标准 $2 \times 2$ 斜对称矩阵 $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$。 -/
def skewJ (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; -1, 0]

/-- 非对称且对称部分非零（实数情形要求能取正值）的代表元
$\operatorname{diag}(1, \rho) + J = \begin{pmatrix} 1 & 1 \\ -1 & \rho \end{pmatrix}$。 -/
def nonSymRepPos (K : Type) [Field K] (ρ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; -1, ρ]

/-- 实数情形非对称且对称部分非零半负定的代表元
$\operatorname{diag}(-1, -\rho) + J = \begin{pmatrix} -1 & 1 \\ -1 & -\rho \end{pmatrix}$。 -/
def nonSymRepNeg (K : Type) [Field K] (ρ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-1, 1; -1, -ρ]

/-- `RepsC`：$M_2(\mathbb{C}) / {\sim}$ 的完全代表元集：
$$
\left\{0,\ \operatorname{diag}(1, 0),\ \operatorname{diag}(1, 1),\
  \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}\right\}
\cup \left\{\begin{pmatrix} 1 & 1 \\ -1 & \rho \end{pmatrix} : \rho \in \mathbb{C}\right\}.
$$
其中前 3 个对应对称矩阵（$c = 0$），$J$ 对应纯斜对称非零矩阵（$c \neq 0, S = 0$），
单参数族 `nonSymRepPos ℂ ρ`（$\rho \in \mathbb{C}$）对应 $c \neq 0, S \neq 0$。 -/
def RepsC : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {A | A = 0 ∨ A = diag2 ℂ 1 0 ∨ A = diag2 ℂ 1 1 ∨
    A = skewJ ℂ ∨ ∃ ρ : ℂ, A = nonSymRepPos ℂ ρ}

/-- `RepsR`：$M_2(\mathbb{R}) / {\sim}$ 的完全代表元集：
$$
\left\{0,\ \operatorname{diag}(1, 0),\ \operatorname{diag}(-1, 0),\
  \operatorname{diag}(1, 1),\ \operatorname{diag}(-1, -1),\ \operatorname{diag}(1, -1),\
  \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}\right\}
\cup \left\{\begin{pmatrix} 1 & 1 \\ -1 & \rho \end{pmatrix} : \rho \in \mathbb{R}\right\}
\cup \left\{\begin{pmatrix} -1 & 1 \\ -1 & -\rho \end{pmatrix} : \rho \ge 0\right\}.
$$ -/
def RepsR : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {A | A = 0 ∨ A = diag2 ℝ 1 0 ∨ A = diag2 ℝ (-1) 0 ∨
    A = diag2 ℝ 1 1 ∨ A = diag2 ℝ (-1) (-1) ∨ A = diag2 ℝ 1 (-1) ∨
    A = skewJ ℝ ∨ (∃ ρ : ℝ, A = nonSymRepPos ℝ ρ) ∨
    (∃ ρ : ℝ, 0 ≤ ρ ∧ A = nonSymRepNeg ℝ ρ)}

end

end awesome_exams.ma111.final.y2024_spring.p3
