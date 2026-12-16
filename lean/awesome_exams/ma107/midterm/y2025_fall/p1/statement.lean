module

public import awesome_exams.ma107.midterm.y2025_fall.p1.defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p1

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 1 题

设 `a, b : ℝ` 为参数，`A(a,b)` 与 `B` 由 `defs.lean` 给出。本文件把题面 (i)–(iv) 四问
精确形式化为四个 `Prop`：
- `p1_1_stmt`：方程组 `A(a,b) X = B` 有解当且仅当 `a + 2b ≠ 0`，且此时解唯一；
- `p1_2_stmt`：当 `a + 2b ≠ 0` 时，方程组的全部解恰为显式向量 `solVec a b`；
- `p1_3_stmt`：矩阵 `A(a,b)` 可逆当且仅当 `a + 2b ≠ 0`；
- `p1_4_stmt`：当 `a + 2b ≠ 0` 时，`A(a,b)` 的逆矩阵为显式矩阵 `invMat a b`，
  并验证 `A * invMat = 1`、`invMat * A = 1` 以及 `A⁻¹ = invMat`。
-/

/-- 第 1(ii) 题给出的显式解向量
$X = \frac{1}{a+2b}(-a,\,-2,\,2(a+b))^{\mathsf T}$，
即 $x_1 = -a/(a+2b)$、$x_2 = -2/(a+2b)$、$x_3 = 2(a+b)/(a+2b)$。 -/
noncomputable abbrev solVec (a b : ℝ) : Fin 3 → ℝ :=
  ![(-a) / (a + 2 * b), (-2) / (a + 2 * b), (2 * (a + b)) / (a + 2 * b)]

/-- 第 1(i) 题：方程组 `A(a,b) X = B` 有解当且仅当 `a + 2 * b ≠ 0`；并且当
`a + 2 * b ≠ 0` 时解唯一（由等价式，`a + 2 * b = 0` 时方程组无解）。 -/
abbrev p1_1_stmt : Prop :=
  ∀ a b : ℝ,
    ((∃ X : Fin 3 → ℝ, matA a b *ᵥ X = vecB) ↔ a + 2 * b ≠ 0) ∧
      (a + 2 * b ≠ 0 → ∃! X : Fin 3 → ℝ, matA a b *ᵥ X = vecB)

/-- 第 1(ii) 题：当 `a + 2 * b ≠ 0` 时，方程组 `A(a,b) X = B` 的全部解恰为
`X = solVec a b`：对任意 `X`，`A(a,b) X = B` 当且仅当 `X = solVec a b`。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a b : ℝ, a + 2 * b ≠ 0 →
    ∀ X : Fin 3 → ℝ, matA a b *ᵥ X = vecB ↔ X = solVec a b

/-- 第 1(iii) 题：矩阵 `A(a,b)` 可逆（即在矩阵环 `M₃(ℝ)` 中为可逆元）当且仅当
`a + 2 * b ≠ 0`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ a b : ℝ, IsUnit (matA a b) ↔ a + 2 * b ≠ 0

/-- 第 1(iv) 题给出的显式逆矩阵：当 `a + 2 * b ≠ 0` 时
$A(a,b)^{-1} = \frac{1}{a+2b}
\begin{bmatrix} b-a & -b & a \\ -3 & 1 & 2 \\ 2a+b & b & -a \end{bmatrix}$。 -/
noncomputable abbrev invMat (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (a + 2 * b)⁻¹ • !![b - a, -b, a; -3, 1, 2; 2 * a + b, b, -a]

/-- 第 1(iv) 题：当 `a + 2 * b ≠ 0` 时，显式矩阵 `invMat a b` 是 `A(a,b)` 的逆矩阵：
`A(a,b) * invMat a b = 1`、`invMat a b * A(a,b) = 1`，从而 `A(a,b)⁻¹ = invMat a b`。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a b : ℝ, a + 2 * b ≠ 0 →
    (matA a b * invMat a b = 1 ∧ invMat a b * matA a b = 1) ∧
      (matA a b)⁻¹ = invMat a b

end

end awesome_exams.ma107.midterm.y2025_fall.p1
