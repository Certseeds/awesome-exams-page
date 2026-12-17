module

public import awesome_exams.ma111.final.y2024_spring.p8.defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p8

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 8 题：命题

题面（$k = \mathbb{C}$，$d \geq 1$，$C_0, \dots, C_{d-1} \in \mathbb{C}$，$C$ 为
$p = x^d + C_{d-1} x^{d-1} + \cdots + C_1 x + C_0$ 的友矩阵，
$p = (x - \lambda_1)^{d_1} \cdots (x - \lambda_t)^{d_t}$ 且 $\lambda_i$ 互异）。
本文件把四个小问写成 `p8_1_stmt` 至 `p8_4_stmt`，整题 `p8_stmt` 为四者合取：

- `p8_1_stmt`：$d = 2$ 时给出 $C$ 到其 Jordan 标准形的显式相似变换
  $C = P J P^{-1}$（按 $p$ 有重根 / 两个互异根分两种情形）；
- `p8_2_stmt`：对递推 $f_0 = 0$、$f_1 = 1$、$f_{n+2} = a f_{n+1} + b f_n$
  （$a, b \in \mathbb{C}$），给出 $f_n$ 关于 $a, b, n$ 的显式公式（不用矩阵）；
- `p8_3_stmt`：$C$ 的次数不超过 $d - 1$ 的零化多项式只有零多项式；
- `p8_4_stmt`：$C$ 的 Jordan 标准形为
  $J_{d_1}(\lambda_1) \oplus \cdots \oplus J_{d_t}(\lambda_t)$，
  即存在可逆矩阵 $P$ 使 $C = P J P^{-1}$。

记号说明见 `defs.lean`（`comp`、`polyP`、`fibRec`、`jordanBlock`、`jordanForm`、
`J2`、`Pdouble`、`Jdistinct`、`Pdistinct`；`lam` 即 $\lambda$，`mu` 即 $\mu$）。
-/

/-- 第 8-1 题（$d = 2$ 时的显式相似变换）：设 $p = x^2 + c_1 x + c_0$，
$C = \begin{pmatrix} 0 & -c_0 \\ 1 & -c_1 \end{pmatrix}$ 为其友矩阵。在
$\mathbb{C}$ 上 $p$ 或有一个重根或有两个互异根，两个分支分别给出显式
$P$ 使 $C = P J P^{-1}$：

- 重根情形：若 $p = (x - \lambda)^2$（即 $c_0 = \lambda^2$、$c_1 = -2\lambda$），
  则 $C = P J P^{-1}$，其中
  $P = \begin{pmatrix} -\lambda & 1 \\ 1 & 0 \end{pmatrix}$（$\det P = -1$），
  $J = \begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$；
- 互异根情形：若 $p = (x - \lambda)(x - \mu)$ 且 $\lambda \neq \mu$，则
  $C = P J P^{-1}$，其中
  $P = \begin{pmatrix} \lambda + c_1 & \mu + c_1 \\ 1 & 1 \end{pmatrix}$
  （$\det P = \lambda - \mu \neq 0$），
  $J = \begin{pmatrix} \lambda & 0 \\ 0 & \mu \end{pmatrix}$。

这里矩阵乘法与求逆均在 $\mathbb{C}$ 上进行，`P⁻¹` 为 Mathlib 的矩阵逆
（当 `P.det` 非零时确为 $P$ 的逆）。 -/
abbrev p8_1_stmt : Prop :=
  (∀ c0 c1 lam : ℂ, polyP 2 ![c0, c1] = (Polynomial.X - Polynomial.C lam) ^ 2 →
      comp 2 ![c0, c1] = Pdouble lam * J2 lam * (Pdouble lam)⁻¹) ∧
  (∀ c0 c1 lam mu : ℂ, lam ≠ mu →
      polyP 2 ![c0, c1] =
        (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) →
      comp 2 ![c0, c1] = Pdistinct c1 lam mu * Jdistinct lam mu * (Pdistinct c1 lam mu)⁻¹)

/-- 第 8-2 题（递推数列的显式公式）：设 $a, b, s \in \mathbb{C}$ 满足
$s^2 = a^2 + 4b$（即 $s$ 是二次方程 $t^2 = a t + b$ 的判别式 $a^2 + 4b$ 的一个
平方根），并记 $r_1 = (a + s)/2$、$r_2 = (a - s)/2$。则对递推
$f_0 = 0$、$f_1 = 1$、$f_{n+2} = a f_{n+1} + b f_n$：

- 若 $s \neq 0$（两个互异特征根），对一切 $n : \mathbb{N}$，
  $f_n = (r_1^n - r_2^n)/s$；
- 若 $s = 0$（即 $a^2 + 4b = 0$，重根 $r_1 = r_2 = a/2$），对一切 $n : \mathbb{N}$，
  $f_n = n \cdot (a/2)^{n-1}$。

为免依赖复平方根的具体选取，命题把 `s` 作为参数、只假设 $s^2 = a^2 + 4b$：
在应用时取 `s = Complex.sqrt (a ^ 2 + 4 * b)`（Mathlib 的复平方根）即可。
公式在 $n = 0$ 处也成立：$r_1^0 - r_2^0 = 0$；第二分支中
$0 \cdot (a/2)^{0 - 1} = 0 \cdot (a/2)^0 = 0$（自然数减法 $0 - 1 = 0$，
且 Lean 中 $x^0 = 1$，包括 $0^0 = 1$）。 -/
abbrev p8_2_stmt : Prop :=
  ∀ (a b s : ℂ), s ^ 2 = a ^ 2 + 4 * b →
    (s ≠ 0 → ∀ n : ℕ,
      fibRec a b n = (((a + s) / 2) ^ n - ((a - s) / 2) ^ n) / s) ∧
    (s = 0 → ∀ n : ℕ, fibRec a b n = (n : ℂ) * (a / 2) ^ (n - 1))

/-- 第 8-3 题：设 $d \geq 1$，$c : \mathrm{Fin}\ d \to \mathbb{C}$，
$C = \text{comp}\ d\ c$ 为友矩阵。若 $q \in \mathbb{C}[x]$ 满足
$\deg q \leq d - 1$ 且 $q$ 零化 $C$（即 $q(C) = 0$，矩阵替换），则 $q = 0$。

形式化中 `q.natDegree ≤ d - 1` 即 $\deg q \leq d - 1$，
`Polynomial.aeval (comp d c) q = 0` 即 $q(C) = 0$，`q = 0` 即零多项式。
前提 $0 < d$ 排除 $d = 0$ 的退化情形：此时 $0 \times 0$ 矩阵为零环，
非零常数多项式 $q = 1$ 也满足 $q(C) = 0$ 且
$\deg q = 0 \leq d - 1 = 0$，命题不真。 -/
abbrev p8_3_stmt : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (c : Fin d → ℂ) (q : Polynomial ℂ),
    q.natDegree ≤ d - 1 → Polynomial.aeval (comp d c) q = 0 → q = 0

/-- 第 8-4 题（$C$ 的 Jordan 标准形）：设 $t \geq 1$，
$d : \mathrm{Fin}\ t \to \mathbb{N}$ 满足每个 $d_i \geq 1$，
$\lambda_1, \dots, \lambda_t \in \mathbb{C}$ 两两互异，$D = \sum_i d_i$，
$c : \mathrm{Fin}\ D \to \mathbb{C}$，且
$p = x^D + \sum_{i < D} c_i x^i = \prod_{i < t} (x - \lambda_i)^{d_i}$。
则 $C = \text{comp}\ D\ c$ 相似于分块对角矩阵
$$
J = J_{d_1}(\lambda_1) \oplus \cdots \oplus J_{d_t}(\lambda_t)
  = \text{jordanForm}\ t\ d\ \lambda,
$$
即存在可逆矩阵 $P$ 使
$C = P J P^{-1}$（等价地 $P^{-1} C P = J$）。形式化中可逆性写作
`IsUnit P.det`（在域 $\mathbb{C}$ 上等价于 $\det P \neq 0$），
`P⁻¹` 为 Mathlib 的矩阵逆。

每个互异特征值 $\lambda_i$ 恰对应一个 $d_i \times d_i$ 的 Jordan 块
$J_{d_i}(\lambda_i)$（对角元 $\lambda_i$、上超对角元 $1$）。
`jordanForm` 用 `Matrix.blockDiagonal'` 在 `Σ i, Fin (d i)` 型上构造分块对角矩阵，
再沿 `finSigmaFinEquiv` 重标号到 `Fin D`；块的排列顺序即给定的
$\lambda_1, \dots, \lambda_t$ 的顺序（Jordan 标准形在块的排列意义下唯一）。 -/
abbrev p8_4_stmt : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (d : Fin t → ℕ), (∀ i, 0 < d i) → ∀ (lam : Fin t → ℂ),
    (∀ i j, i ≠ j → lam i ≠ lam j) → ∀ (c : Fin (∑ i, d i) → ℂ),
      polyP (∑ i, d i) c = ∏ i : Fin t, (Polynomial.X - Polynomial.C (lam i)) ^ (d i) →
        ∃ P : Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) ℂ, IsUnit P.det ∧
          comp (∑ i, d i) c = P * jordanForm t d lam * P⁻¹

/-- 第 8 题全部小问（8-1 至 8-4）的合取。 -/
abbrev p8_stmt : Prop := p8_1_stmt ∧ p8_2_stmt ∧ p8_3_stmt ∧ p8_4_stmt

end

end awesome_exams.ma111.final.y2024_spring.p8
