module

public import awesome_exams.ma103.final.y2024_spring.p1_1.defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-1

题面：设 $A$ 为 $m \times m$ 实对称矩阵，问下列断言中哪一个是假的：
(A) 若 $v_1, v_2$ 为 $m$ 维实列向量且 $A v_1 = v_1$、$A v_2 = 0$，则 $v_1$ 与 $v_2$ 正交；
(B) 存在实可逆矩阵 $P$ 使 $P^{-1} A P$ 为对角矩阵；
(C) $A$ 有 $m$ 个互不相同的特征值；
(D) $A$ 的互异特征值的代数重数之和为 $m$。

正确选项为 (C)：实对称矩阵未必有 $m$ 个互异特征值，例如单位矩阵 $I_m$
（$m \ge 1$）的特征值全为 $1$。(A) 由实对称矩阵不同特征值的特征子空间互相正交成立；
(B) 由实对称矩阵可正交对角化成立；(D) 对实对称矩阵（特征多项式在 $\mathbb{R}$ 上完全分裂）
及一般复方阵均成立（特征多项式次数为 $m$）。
因此本命题实质断言 (C) 作为全称断言是假的，即存在实对称方阵没有 $m$ 个互异特征值。
-/

/-- 1-1：全称断言 (C)“任意 $m \times m$ 实对称矩阵都有 $m$ 个互异特征值”为假：
存在实对称方阵 $A$ 不具有 $m$ 个互不相同的实特征值（反例如 $2 \times 2$ 单位矩阵）。 -/
abbrev p1_1_stmt : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ), A.IsSymm ∧ ¬ HasMDistinctEigenvalues A

end

end awesome_exams.ma103.final.y2024_spring.p1_1
