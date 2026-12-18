module

public import awesome_exams.ma101a.midterm.y2024_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 4 题（三角和数列的不等式与极限）

原题面（四、（本题满分 15 分））：

> 设
> $$
> a_n = \sum_{i=1}^n \sin \frac{i}{n^2}, \quad b_n = \sum_{i=1}^n \frac{i}{n^2}, \quad
> c_n = \sum_{i=1}^n \tan \frac{i}{n^2}, \quad (n = 1, 2, \dots)
> $$
> 4-1 证明：$a_n < b_n < c_n$
> 4-2 求 $\lim \limits_{n \to \infty} \frac{a_n}{c_n}$
> 4-3 求 $\lim \limits_{n \to \infty} a_n$
> （注：本题可以直接使用关于 $\sin x$，$x$ 与 $\tan x$ 的不等式）

数列 $a, b, c$ 已在 `defs.lean` 中按题面定义（`n : ℕ` 为指标，
`∑ i ∈ Finset.Icc (1 : ℕ) n, ...`；`n = 0` 时为空和 `0`）。

形式化约定、极限值核对与陷阱说明：

- 4-1「证明：$a_n < b_n < c_n$」：
  - 题面明确 $n = 1, 2, \dots$，故编码为
    `∀ n : ℕ, 1 ≤ n → a n < b n ∧ b n < c n`，把 `1 ≤ n` 作为显式前提。
  - 之所以必须带 `1 ≤ n`：当 `n = 0` 时三个和都是空和 `0`，严格不等式
    `0 < 0` 不成立；而题面本来就不对 `n = 0` 下断言。
  - 数学上，对 $n \ge 1$、$1 \le i \le n$，有
    $x := i / n^2 \in (0, 1/n] \subseteq (0, 1]$，且 $1 < \pi/2$，
    于是由 $\sin x < x < \tan x$（$0 < x < \pi/2$）逐项取严格不等式再求和；
    这里只陈述结论，不写证明。
- 4-2「求 $\lim_{n \to \infty} a_n / c_n$」：
  - 数学结论为 `1`。核对：$b_n = \frac{1}{n^2}\sum_{i=1}^n i = \frac{n(n+1)}{2n^2}
    = \frac{n+1}{2n}$。由于被加项 $i/n^2$ 一致趋于 $0$（在 $[0, 1/n]$ 上），
    由 $\frac{\sin x}{x} \to 1$ 与 $\frac{\tan x}{x} \to 1$（$x \to 0$）可得
    $a_n / b_n \to 1$ 且 $c_n / b_n \to 1$，从而
    $a_n / c_n = (a_n / b_n) / (c_n / b_n) \to 1$。
  - 编码为 `Tendsto (fun n : ℕ => a n / c n) atTop (𝓝 1)`。
  - 陷阱：`n = 0` 时 `c 0 = 0`，Lean 中 `0 / 0 = 0`，故 `a 0 / c 0 = 0`；
    但 `atTop` 只关心最终成立的 $n$，且对充分大的 $n$ 有 $c_n > 0$，
    `n = 0` 处的约定值不影响极限。
- 4-3「求 $\lim_{n \to \infty} a_n$」：
  - 数学结论为 `1 / 2`。核对：$a_n = b_n \cdot (a_n / b_n)$，
    其中 $b_n = \frac{n+1}{2n} \to \frac12$，且由 4-2 的核对过程 $a_n / b_n \to 1$，
    故 $a_n \to \frac12$。
  - 编码为 `Tendsto a atTop (𝓝 (1 / 2))`（`a : ℕ → ℝ` 直接作为函数使用）。
- 其他约定与陷阱：
  - `autoImplicit = false`（见 `lakefile.toml`），所有变量均显式标注类型：
    `n : ℕ`、`fun n : ℕ => ...`、`(1 : ℕ)`、`(1 / 2 : ℝ)` 由 `𝓝` 的参数类型推断为实数。
  - `ℕ → ℝ` 转换：`defs.lean` 中每处 `i`、`n` 都写成 `(i : ℝ)`、`(n : ℝ)`，
    并注意分母是 `(n : ℝ) ^ 2`（实数幂），不是自然数幂再转换。
  - 数列极限 $n \to \infty$ 用 `atTop`（`Filter.atTop` on `ℕ`）；
    `open scoped Topology` 提供 `𝓝` 记号。
  - 分母：4-1、4-3 中的不等式与极限不涉及除以 $n^2$ 以外的分母；
    4-2 中除以 $c_n$，当 $n \ge 1$ 时 $c_n > 0$（每项 $\tan(i/n^2) > 0$），
    不出现真正的除零问题。
  - `p4_stmt` 为 4-1、4-2、4-3 三个小问结论的合取。
-/

/-- 4-1：对一切 $n \ge 1$，证明 $a_n < b_n < c_n$。

编码为 `∀ n : ℕ, 1 ≤ n → a n < b n ∧ b n < c n`；前提 `1 ≤ n` 对应题面
$(n = 1, 2, \dots)$，排除 `n = 0` 时三者和皆为 `0`、严格不等式不成立的情形。 -/
abbrev p4_1_stmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n < b n ∧ b n < c n

/-- 4-2：求 $\lim_{n \to \infty} \frac{a_n}{c_n}$，结论为 `1`。

编码为 `Tendsto (fun n : ℕ => a n / c n) atTop (𝓝 1)`。`n = 0` 处 Lean 中
`c 0 = 0`、`0 / 0 = 0`，但 `atTop` 只看最终行为，不影响该极限。 -/
abbrev p4_2_stmt : Prop :=
  Tendsto (fun n : ℕ => a n / c n) atTop (𝓝 1)

/-- 4-3：求 $\lim_{n \to \infty} a_n$，结论为 `1 / 2`。

编码为 `Tendsto a atTop (𝓝 (1 / 2))`；因 $b_n = \frac{n+1}{2n}\to\frac12$
且 $a_n \sim b_n$，极限值为 $\frac12$。 -/
abbrev p4_3_stmt : Prop :=
  Tendsto a atTop (𝓝 (1 / 2))

/-- 第 4 题合取命题：4-1、4-2、4-3 三个小问的结论同时成立。 -/
abbrev p4_stmt : Prop := p4_1_stmt ∧ p4_2_stmt ∧ p4_3_stmt

end

end awesome_exams.ma101a.midterm.y2024_fall.p4
