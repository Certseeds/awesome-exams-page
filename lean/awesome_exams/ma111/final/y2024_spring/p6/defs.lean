module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 6 题：定义

题面（第 6 题公共题干）：令 $k := \mathbb{C}$。对 $A \in M_n(k)$ 定义矩阵指数

$$e^A := \sum_{i=0}^{\infty} \frac{A^i}{i!},$$

其中约定 $A^0 = I$；已知级数恒收敛，且当 $[A,B]=0$ 时 $e^{A+B} = e^A e^B$。
矩阵 $A$ 的**对数**是满足 $e^B = A$ 的矩阵 $B$。本文件给出四小问共用的记号与对象，
矩阵一律取 `Matrix (Fin n) (Fin n) ℂ`（维数 `n : ℕ`）：

- `mexp B`：矩阵指数 $e^B$。直接取 Mathlib 的 `NormedSpace.exp` 在矩阵上的限制。
  `NormedSpace.exp` 定义在任意满足 `[Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]`
  的类型上，其值是幂级数 $\sum_{i=0}^{\infty} (i!)^{-1} \bullet B^i$
  （约定 $B^0 = 1$ 由 `pow_zero` 给出），不依赖范数的选取；矩阵类型已有上述实例，
  故 `NormedSpace.exp` 可直接作用在矩阵上，无需为矩阵指定范数。
  Mathlib 中矩阵指数的专用引理（`Matrix.exp_diagonal`、`Matrix.exp_add_of_commute`、
  `Matrix.exp_neg`、`Matrix.exp_zsmul`、`Matrix.exp_conj`、`Matrix.exp_conjTranspose`、
  `Matrix.isUnit_exp` 等，见 `Mathlib.Analysis.Normed.Algebra.MatrixExponential`）
  只要求元素环 `ℂ` 是（完备）赋范环，不需要矩阵上的范数；若要使用一般的
  `NormedSpace.exp_*` 引理，可 `open scoped Matrix.Norms.Operator` 取得矩阵的算子范数
  `NormedRing`/`NormedAlgebra` 实例（`mexp` 的值不依赖该选择）。
- `IsLog A B`：`B` 是 `A` 的对数，即 `mexp B = A`。
- `IsUnitary A`：`A` 是酉矩阵，即 `Aᴴ * A = 1`（`Aᴴ` 为共轭转置 `Matrix.conjTranspose`，
  `1` 为矩阵单位元）。
- `IsSkewHermitian B`：`B` 是斜 Hermite 矩阵，即 `Bᴴ = -B`（题面 6-3 中写作
  $B^t = -B$，按 “skew-Hermitian” 应为共轭转置 $B^* = -B$，即 `Bᴴ = -B`）。
- `diagLog k1 k2`：对角矩阵 $\operatorname{diag}(2\pi i k_1,\, 2\pi i k_2)$，
  用于 6-1 中满足 $e^B = I$ 的矩阵 $B$ 的分类（$k_1, k_2 \in \mathbb{Z}$）。
- `Aθ θ`：6-2 的实旋转矩阵
  $A_\theta = \begin{bmatrix}\cos\theta & -\sin\theta\\ \sin\theta & \cos\theta\end{bmatrix}$
  视为复矩阵（$\theta \in \mathbb{R}$）。
- `P`：6-2 中由 $A_\theta$ 的两个特征向量 $v_+ = (1, -i)$（特征值 $e^{i\theta}$）与
  $v_- = (1, i)$（特征值 $e^{-i\theta}$）为列构成的矩阵
  $P = \begin{bmatrix}1 & 1\\ -i & i\end{bmatrix}$，可逆，且
  $A_\theta = P \operatorname{diag}(e^{i\theta}, e^{-i\theta}) P^{-1}$。
- `logDiag2 θ k l`：对角矩阵
  $\operatorname{diag}(i(\theta + 2\pi k),\, i(-\theta + 2\pi l))$，
  用于 6-2 中 $A_\theta$ 的对数分类（$k, l \in \mathbb{Z}$）。

记号约定：`ℂ` 的虚数单位为 `Complex.I`，圆周率为 `Real.pi`，实数角度为 `θ : ℝ`；
`Aθ` 中的 `cos`/`sin` 取 `Real.cos`/`Real.sin` 再映入 `ℂ`。
`⁻¹` 是 Mathlib 的矩阵逆 `Matrix.inv`（`Matrix (Fin n) (Fin n) ℂ` 已有 `Inv` 实例），
`IsUnit S.det`（`S` 的行列式是 `ℂ` 中的可逆元，即 `S.det ≠ 0`）保证 `S⁻¹` 为真正的逆矩阵。

退化情形 `n = 0`：`Matrix (Fin 0) (Fin 0) ℂ` 只有一个空矩阵（零环，`1 = 0`），
相关命题按空矩阵理解；`mexp` 按上述定义作用于空矩阵。
-/

/-- `mexp B`：矩阵 `B` 的指数 $e^B = \sum_{i=0}^{\infty} B^i / i!$，
取 Mathlib 的 `NormedSpace.exp` 在 `Matrix (Fin n) (Fin n) ℂ` 上的限制。
`NormedSpace.exp` 定义在任意 `[Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]` 上，
其值等于幂级数 `∑' i, (i! : ℚ)⁻¹ • B ^ i`（约定 `B ^ 0 = 1`），与范数选取无关。 -/
noncomputable def mexp {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp B

/-- `IsLog A B`：`B` 是 `A` 的对数，即 `e^B = A`（`mexp B = A`）。
各小问命题中直接写作 `mexp B = A`，此定义作为记号备用。 -/
def IsLog {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  mexp B = A

/-- `IsUnitary A`：`A` 是 `n × n` 复酉矩阵，即 `Aᴴ * A = 1`，
其中 `Aᴴ` 是 `A` 的共轭转置（`Matrix.conjTranspose`），`1` 为矩阵单位元。
`n = 0` 时空矩阵满足此式。 -/
def IsUnitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᴴ * A = 1

/-- `IsSkewHermitian B`：`B` 是斜 Hermite 矩阵，即 `Bᴴ = -B`
（共轭转置等于负矩阵；题面 6-3 的 `B^t = -B` 按 “skew-Hermitian” 理解为共轭转置）。 -/
def IsSkewHermitian {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Bᴴ = -B

/-- 6-1 用的对角矩阵 `diagLog k1 k2`：$\operatorname{diag}(2\pi i k_1,\, 2\pi i k_2)$，
$k_1, k_2 \in \mathbb{Z}$。 -/
noncomputable def diagLog (k1 k2 : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 =>
    if i = 0 then (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k1 : ℂ)
    else (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k2 : ℂ)

/-- 6-2 的矩阵 `Aθ θ`：
$A_\theta = \begin{bmatrix}\cos\theta & -\sin\theta\\ \sin\theta & \cos\theta\end{bmatrix}$，
其中 $\theta \in \mathbb{R}$，矩阵视为复矩阵（元素为 `Real.cos θ`、`Real.sin θ` 映入 `ℂ`）。 -/
noncomputable def Aθ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (-(Real.sin θ) : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- 6-2 的换基矩阵 `P`：$P = \begin{bmatrix}1 & 1\\ -i & i\end{bmatrix}$，
两列分别为 $A_\theta$ 的特征向量 $v_+ = (1, -i)$（特征值 $e^{i\theta}$）与
$v_- = (1, i)$（特征值 $e^{-i\theta}$）。`P.det = 2i` 是 `ℂ` 中的可逆元，
故 `P⁻¹` 为真正的逆矩阵，且 $P^{-1} A_\theta P = \operatorname{diag}(e^{i\theta}, e^{-i\theta})$。 -/
def P : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; -Complex.I, Complex.I]

/-- 6-2 用的对角矩阵 `logDiag2 θ k l`：
$\operatorname{diag}(i(\theta + 2\pi k),\, i(-\theta + 2\pi l))$，$k, l \in \mathbb{Z}$。
其指数为 $\operatorname{diag}(e^{i\theta}, e^{-i\theta})$
（因为 $e^{i(\theta + 2\pi k)} = e^{i\theta}$ 且 $e^{i(-\theta + 2\pi l)} = e^{-i\theta}$）。 -/
noncomputable def logDiag2 (θ : ℝ) (k l : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 =>
    if i = 0 then Complex.I * ((θ : ℂ) + (2 : ℂ) * (Real.pi : ℂ) * (k : ℂ))
    else Complex.I * (-(θ : ℂ) + (2 : ℂ) * (Real.pi : ℂ) * (l : ℂ))

end

end awesome_exams.ma111.final.y2024_spring.p6
