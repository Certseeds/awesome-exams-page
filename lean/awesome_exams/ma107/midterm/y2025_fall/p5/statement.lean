module

public import awesome_exams.ma107.midterm.y2025_fall.p5.defs
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p5

open Polynomial

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 5 题

设 $K$ 为任意域，$V = K[X]_{\le 2}$，$W = K[X]_{\le 3}$，有序基
$B = (1, X, X^2)$、$C = (1, X, X^2, X^3)$ 及线性变换
$T : V \to W,\ f(X) \mapsto (X - 1)f(X)$ 由 `defs.lean` 给出。
本文件把题面 (i)–(iv) 四问精确形式化为四个 `Prop`：
- `p5_1_stmt`：$T(1), T(X), T(X^2)$ 在有序基 $C$ 下的坐标向量分别为
  $(-1, 1, 0, 0)^{\mathsf T}$、$(0, -1, 1, 0)^{\mathsf T}$、$(0, 0, -1, 1)^{\mathsf T}$；
- `p5_2_stmt`：$T$ 在有序基 $B, C$ 下的矩阵表示 $M_{B,C}(T)$（第 $j$ 列为 $T(b_j)$ 的
  $C$-坐标）等于 $4 \times 3$ 矩阵
  $\begin{bmatrix} -1 & 0 & 0 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{bmatrix}$；
- `p5_3_stmt`：$f(X) = 1 + 2X + 3X^2 \in V$ 在 $T$ 下的像为
  $T(f) = 3X^3 - X^2 - X - 1$；
- `p5_4_stmt`：$T$ 在有序基 $B, D$（$D = (X^3, X^2, X, 1)$）下的矩阵表示
  $M_{B,D}(T)$（第 $j$ 列为 $T(b_j)$ 的 $D$-坐标）等于 $4 \times 3$ 矩阵
  $\begin{bmatrix} 0 & 0 & 1 \\ 0 & 1 & -1 \\ 1 & -1 & 0 \\ -1 & 0 & 0 \end{bmatrix}$。
-/

/-- 第 5(i) 题：对任意域 $K$，$T(1), T(X), T(X^2)$ 在有序基
$C = (1, X, X^2, X^3)$ 下的坐标向量分别为 $(-1, 1, 0, 0)^{\mathsf T}$、
$(0, -1, 1, 0)^{\mathsf T}$、$(0, 0, -1, 1)^{\mathsf T}$；等价地，
$T(1) = -1 \cdot 1 + 1 \cdot X$，$T(X) = -X + X^2$，
$T(X^2) = -X^2 + X^3$。 -/
noncomputable abbrev p5_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    coordC K (T K (basisB K 0)) = ![-1, 1, 0, 0] ∧
      coordC K (T K (basisB K 1)) = ![0, -1, 1, 0] ∧
        coordC K (T K (basisB K 2)) = ![0, 0, -1, 1]

/-- 第 5(ii) 题：对任意域 $K$，$T$ 在有序基 $B, C$ 下的矩阵表示
$M_{B,C}(T)$（第 $j$ 列为 $T(b_j)$ 的 $C$-坐标）为
$\begin{bmatrix} -1 & 0 & 0 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \\ 0 & 0 & 1 \end{bmatrix}$。 -/
noncomputable abbrev p5_2_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    matrixBC K (T K) = !![ -1, 0, 0; 1, -1, 0; 0, 1, -1; 0, 0, 1]

/-- 第 5(iii) 题：对任意域 $K$，多项式 $f(X) = 1 + 2X + 3X^2$ 在 $T$ 下的像为
$T(f) = 3X^3 - X^2 - X - 1$。 -/
noncomputable abbrev p5_3_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    ((T K (f0 K) : W K) : K[X]) = 3 * X ^ 3 - X ^ 2 - X - 1

/-- 第 5(iv) 题：对任意域 $K$，取 $W$ 的有序基 $D = (X^3, X^2, X, 1)$，
$T$ 在有序基 $B, D$ 下的矩阵表示 $M_{B,D}(T)$（第 $j$ 列为 $T(b_j)$ 的
$D$-坐标）为
$\begin{bmatrix} 0 & 0 & 1 \\ 0 & 1 & -1 \\ 1 & -1 & 0 \\ -1 & 0 & 0 \end{bmatrix}$。 -/
noncomputable abbrev p5_4_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    matrixBD K (T K) = !![0, 0, 1; 0, 1, -1; 1, -1, 0; -1, 0, 0]

end

end awesome_exams.ma107.midterm.y2025_fall.p5
