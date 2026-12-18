module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p6

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 6 题（证明题：数列收敛与 f(ε) 的右极限）

原题面（六、（本题满分 8 分））：

> 设数列 $\{a_n\}$ 满足，对任意 $\varepsilon > 0$，存在实数 $f(\varepsilon)$ 和正整数 $N$，
> 使得 $|a_n - f(\varepsilon)| < \varepsilon$ 对一切 $n > N$ 成立。
> 证明：$\{a_n\}$ 收敛，且
> $$
> \lim \limits_{n \to \infty} a_n = \lim \limits_{\varepsilon \to 0^+} f(\varepsilon)
> $$

## 形式化约定

命题 `p6_stmt` 编码为：

- 量词与前提：`∀ (a : ℕ → ℝ) (f : ℝ → ℝ),`
  `(∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → |a n - f ε| < ε) →`
- 结论：`∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧`
  `Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)`

逐项说明：

- **数列**：$\{a_n\}$ 取 `a : ℕ → ℝ`，$a_n$ 即 `a n`。`ℕ` 从 $0$ 开始，但题面的条件只对
  充分大的 $n$（$n > N$）有要求，故 $a_0$ 的取值无关紧要。
- **$f$ 是函数而非逐点存在量词**：题面写「存在实数 $f(\varepsilon)$」，即对每个
  $\varepsilon > 0$ 有一个实数与之对应，记号 $f(\varepsilon)$ 本身表明它是 $\varepsilon$
  的函数。故在命题开头统一量化 `f : ℝ → ℝ`，而不是在 $\forall \varepsilon$ 内部保留
  `∃ c : ℝ`。这既符合题面记号，也使得结论中可以谈论 $f$ 的极限。题面只约束
  $\varepsilon > 0$ 时的 $f(\varepsilon)$，对 $\varepsilon \le 0$ 的取值无任何要求；
  形式化中 `f` 在 $\varepsilon \le 0$ 处可取任意值，不影响命题（右极限只看 $\varepsilon > 0$
  一侧）。
- **正整数 $N$**：编码为 `N : ℕ` 并附加 `0 < N`，字面对应「正整数 $N$」；等价写法是
  `1 ≤ N`。也可省略正性（因为只关心充分大的 $n$，把非正 $N$ 换成 `max N 1` 不改变条件），
  但保留 `0 < N` 更忠实于题面且不改变真假。量词顺序为
  `∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → ...`：$N$ 只依赖 $\varepsilon$，不依赖 $n$。
- **$n > N$**：`ℕ` 上的严格小于写作 `N < n`；`|a_n - f(ε)| < ε` 写作
  `|a n - f ε| < ε`（实数绝对值与减法，严格不等号）。
- **前提的量词顺序**：`∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ...` 与题面
  「对任意 $\varepsilon > 0$，存在 … $N$，使得 … 对一切 $n > N$ 成立」一致。
- **结论：两个极限存在且相等**：
  - 「$\{a_n\}$ 收敛」在 $\mathbb{R}$ 中即存在 $L \in \mathbb{R}$ 使
    `Tendsto a atTop (𝓝 L)`（$n \to \infty$ 用 `ℕ` 上的 `atTop` 滤子）。
  - 「$\lim_{\varepsilon \to 0^+} f(\varepsilon)$ 存在且等于同一 $L$」即
    `Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)`。
  - 结论合写为 `∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧ Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)`：
    同一个存在量词 `∃ L` 同时见证两个 `Tendsto`，从而既断言两者都存在、又断言其值相等。
    反之，若分别有 `∃ L, Tendsto a atTop (𝓝 L)` 与 `∃ M, Tendsto f (𝓝[>] 0) (𝓝 M)`
    且 $L = M$，取共同的 $L$ 即得上式；反之显然。由于 $\mathbb{R}$ 的极限唯一，两种表述
    等价。若只写成两个互不相干的 `Tendsto`/存在断言而不共享 $L$，就无法表达题面的
    「两极限相等」。
  - 注意 `𝓝[>] (0 : ℝ)` 是右邻域滤子 `nhdsWithin 0 (Set.Ioi 0)`（即 $\varepsilon \to 0^+$，
    只允许 $\varepsilon > 0$ 且 $\varepsilon \to 0$），**不能**写成双边 `𝓝 (0 : ℝ)`：
    前提只对 $\varepsilon > 0$ 给出约束，$f$ 在 $\varepsilon \le 0$ 处无行为要求，
    双边极限可能不存在或不同。
- **`autoImplicit = false`**（见 `lakefile.toml`）：所有绑定变量均显式标注类型
  （`a : ℕ → ℝ`、`f : ℝ → ℝ`、`ε : ℝ`、`N : ℕ`、`n : ℕ`、`L : ℝ`、`(0 : ℝ)`），
  不依赖自动隐式绑定。
- `open Filter` 提供 `atTop`、`Tendsto`；`open scoped Topology` 提供 `𝓝` 与 `𝓝[>]` 记号。

## 陷阱排查

1. **$f$ 写成逐点存在量词**：`∀ ε > 0, ∃ c : ℝ, ∃ N, ...` 后无法在结论中写 `f` 的极限；
   题面的 $f(\varepsilon)$ 是函数值，故取整体 `f : ℝ → ℝ`。
2. **$N$ 的正性**：`N : ℕ` 已保证非负，但题面要求「正整数」，故加 `0 < N`。
3. **`n > N` 方向**：Lean 中写 `N < n`，不可写成 `n < N`。
4. **右极限滤子**：`𝓝[>] (0 : ℝ)` 而非 `𝓝 (0 : ℝ)`；也不应误用 `atTop` 于 `ℝ`。
5. **收敛与极限相等**：必须共享 `∃ L`；分开的存在性加等式虽等价，但共享 `∃ L` 更紧凑。
6. **量词顺序**：`∀ a f, (∀ ε > 0, ∃ N, ∀ n > N, ...) → ∃ L, ...`；
   注意 `ε` 与 `N` 的依赖关系是 `∀ ε ∃ N`，而 `n` 在最内层。
7. **不写证明**：本文件只声明 `p6_stmt`，证明留待 `solution.lean`（另由后续流程处理）。
-/

/-- 第 6 题（证明题，结论为真）：设数列 $a : \mathbb{N} \to \mathbb{R}$ 对任意
$\varepsilon > 0$ 存在 $f(\varepsilon) \in \mathbb{R}$ 与正整数 $N$，使对一切 $n > N$
有 $|a_n - f(\varepsilon)| < \varepsilon$。则存在实数 $L$，使得
$a_n \to L$（$n \to \infty$）且 $f(\varepsilon) \to L$（$\varepsilon \to 0^+$）。

编码为：
- `∀ (a : ℕ → ℝ) (f : ℝ → ℝ),`
  `(∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → |a n - f ε| < ε) →`
- `∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧`
  `Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)`。
其中同一个 `∃ L` 同时见证 `a` 的收敛与 `f` 的右极限并强制二者相等；
`𝓝[>] (0 : ℝ)` 为 $\varepsilon \to 0^+$ 的右邻域滤子；`0 < N` 编码「正整数 $N$」。 -/
abbrev p6_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (f : ℝ → ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → |a n - f ε| < ε) →
      ∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧ Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)

end

end awesome_exams.ma101a.midterm.y2024_fall.p6
