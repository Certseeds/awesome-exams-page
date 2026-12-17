module

public import awesome_exams.ma111.final.y2024_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 6 题命题

本文件形式化第 6 题四小问（公共题干：$k := \mathbb{C}$，$e^A := \sum_{i=0}^\infty A^i/i!$，
$A^0 = I$，矩阵 $B$ 是 $A$ 的对数当且仅当 $e^B = A$）：

- `p6_1_stmt`（6-1）：$2 \times 2$ 单位矩阵的全部对数。`B` 是 `I` 的对数
  （`mexp B = 1`）当且仅当存在 $k_1, k_2 \in \mathbb{Z}$ 与可逆矩阵 `S`
  （`IsUnit S.det`）使 `B = S * diag(2πi k1, 2πi k2) * S⁻¹`；也就是 `B` 可对角化
  且特征值全在 $2\pi i \mathbb{Z}$ 中（`k1 = k2` 时为标量矩阵 $2\pi i k\, I$，
  也包含在此形式中）。
- `p6_2_stmt`（6-2）：设 $\theta \in \mathbb{R}$ 且 $\sin\theta \neq 0$，
  $A_\theta = \begin{bmatrix}\cos\theta & -\sin\theta\\ \sin\theta & \cos\theta\end{bmatrix}$。
  `B` 是 `A_θ` 的对数（`mexp B = Aθ θ`）当且仅当存在 $k, l \in \mathbb{Z}$ 使
  `B = P * diag(i(θ+2πk), i(-θ+2πl)) * P⁻¹`。这里
  $P = \begin{bmatrix}1 & 1\\ -i & i\end{bmatrix}$ 的列为 $A_\theta$ 的特征向量
  $v_+ = (1, -i)$、$v_- = (1, i)$（特征值 $e^{i\theta}$、$e^{-i\theta}$，由
  $\sin\theta \neq 0$ 互异）；`B` 与 $e^B = A_\theta$ 交换，故保持 $A_\theta$ 的两个
  一维特征空间，从而在此基下对角化，对角元必为 $i\theta + 2\pi i k$ 与
  $-i\theta + 2\pi i l$。
- `p6_3_stmt`（6-3）：对酉矩阵 `A`（`IsUnitary A`，即 `Aᴴ * A = 1`），存在斜 Hermite
  的对数 `B`（`IsSkewHermitian B`，即 `Bᴴ = -B`）使 `e^B = A`。
  （由谱定理/酉对角化，写 `A = U diag(e^{iφ_j}) Uᴴ`，取 `B = U diag(iφ_j) Uᴴ`。）
- `p6_4_stmt`（6-4）：`A` 存在对数当且仅当 `A` 可逆：
  `(∃ B, mexp B = A) ↔ IsUnit A.det`（`A.det` 是 `ℂ` 中的可逆元，即 `A.det ≠ 0`）。
  可逆矩阵均有对数（Jordan 形/乘法 Jordan 分解）；不可逆矩阵有零特征值，
  而 `e^B` 恒可逆（`det (e^B) = e^{tr B} ≠ 0`），故无对数。
- `p6_stmt`：以上四小问的合取。

记号：`mexp`、`IsUnitary`、`IsSkewHermitian`、`diagLog`、`Aθ`、`P`、`logDiag2`
的定义见 `defs.lean`；`⁻¹` 为矩阵逆，`Aᴴ` 为共轭转置，`1` 为矩阵单位元，
`mexp B` 为矩阵指数 $e^B$。退化情形 `n = 0`（空矩阵）下四问均按定义直接成立
（6-1、6-2 的维数固定为 2，不涉及 `n = 0`）。
-/

/-- 6-1：$2 \times 2$ 单位矩阵 `I` 的全部对数。`B` 满足 `mexp B = 1` 当且仅当
存在整数 `k1 k2` 与可逆矩阵 `S`（`IsUnit S.det`）使
`B = S * diagLog k1 k2 * S⁻¹`，即
`B = S * diag(2πi k1, 2πi k2) * S⁻¹`；等价地，`B` 可对角化且特征值均在
$2\pi i \mathbb{Z}$ 中（`k1 = k2` 时即标量矩阵 $2\pi i k\, I$，包含在存在量词中）。 -/
abbrev p6_1_stmt : Prop :=
  ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
    mexp B = 1 ↔
      ∃ (k1 k2 : ℤ) (S : Matrix (Fin 2) (Fin 2) ℂ),
        IsUnit S.det ∧ B = S * diagLog k1 k2 * S⁻¹

/-- 6-2：设 $\theta \in \mathbb{R}$ 且 $\sin\theta \neq 0$，$A_\theta$ 为旋转矩阵
$\begin{bmatrix}\cos\theta & -\sin\theta\\ \sin\theta & \cos\theta\end{bmatrix}$ 的复矩阵版本。
`B` 是 `A_θ` 的对数当且仅当存在整数 `k l` 使
`B = P * diag(i(θ+2πk), i(-θ+2πl)) * P⁻¹`，
其中 `P = [[1, 1], [-i, i]]`（列为特征向量 `(1,-i)`、`(1,i)`），
`logDiag2 θ k l = diag(i(θ+2πk), i(-θ+2πl))`。 -/
abbrev p6_2_stmt : Prop :=
  ∀ (θ : ℝ), Real.sin θ ≠ 0 → ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
    mexp B = Aθ θ ↔ ∃ k l : ℤ, B = P * logDiag2 θ k l * P⁻¹

/-- 6-3：对任意 `n` 与 `n × n` 复酉矩阵 `A`（`IsUnitary A`，即 `Aᴴ * A = 1`），
存在斜 Hermite 矩阵 `B`（`IsSkewHermitian B`，即 `Bᴴ = -B`）使 `mexp B = A`，
即 `A` 有斜 Hermite 的对数。 -/
abbrev p6_3_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    IsUnitary A → ∃ B : Matrix (Fin n) (Fin n) ℂ, IsSkewHermitian B ∧ mexp B = A

/-- 6-4：对任意 `n` 与 `n × n` 复矩阵 `A`，`A` 存在对数当且仅当 `A` 可逆：
`(∃ B, mexp B = A) ↔ IsUnit A.det`（`A.det` 是 `ℂ` 中的可逆元，即 `A.det ≠ 0`）。 -/
abbrev p6_4_stmt : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∃ B : Matrix (Fin n) (Fin n) ℂ, mexp B = A) ↔ IsUnit A.det

/-- 第 6 题总命题：`6-1` 至 `6-4` 四小问的合取。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt ∧ p6_3_stmt ∧ p6_4_stmt

end

end awesome_exams.ma111.final.y2024_spring.p6
