module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p4

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 4 题：定义

题面：设 $k$ 为域，$a_0, \dots, a_{n-1} \in k$。考虑 $n \times n$ 矩阵 $A$，
其元素为
$$
A_{ij} = \begin{cases} a_{j-i}, & i \le j, \\ 0, & i > j. \end{cases}
$$

本文件定义 `matA K n a`：以 `Fin n`（0-based）为行列下标，
对角元（$i = j$）为 `a 0`（即 $a_0$），上三角（$i < j$）为 `a (j - i)`，
下三角（$i > j$）为 `0`。这是上三角 Toeplitz 矩阵。
-/

/-- 第 4 题给定的 $n \times n$ 矩阵 $A$，其中 `a : Fin n → K` 给出系数
$a_0, \dots, a_{n-1}$（`a i` 即 $a_i$）。对 0-based 下标 `i j : Fin n`：
若 `i.val ≤ j.val`（题面的 $i \le j$）则 `matA K n a i j = a ⟨j.val - i.val, _⟩`
（题面的 $a_{j-i}$），否则为 `0`。因此主对角线恒为 `a 0`（$a_0$），
第一上对角线为 `a 1`（$a_1$），下三角全为 `0`。 -/
def matA.{u} (K : Type u) [Field K] (n : ℕ) (a : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val ≤ j.val then a ⟨j.val - i.val, by have := j.isLt; omega⟩ else 0

end

end awesome_exams.ma111.midterm.y2024_spring.p4
