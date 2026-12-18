module

public import awesome_exams.ma101a.midterm.y2024_fall.p3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 3 题（分段函数的导数与导函数的不连续性）

原题面（三、（本题满分 15 分））：

> 考虑函数
> $$
> f(x) =
> \begin{cases}
> x^2 \sin \frac{1}{x}, & x \neq 0 \\
> 0, & x = 0
> \end{cases}
> $$
> 3-1 求 $f'(0)$ 的值
> 3-2 证明：导函数 $f'(x)$ 在 $x = 0$ 处不连续

其中函数 $f$ 已在 `defs.lean` 中按题面定义为
`noncomputable def f (x : ℝ) : ℝ := if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)`。

形式化约定与关键编码选择：

- 3-1「求 $f'(0)$ 的值」：结论是 $f'(0) = 0$。
  - 采用 `HasDerivAt f 0 0` 编码，它断言 $f$ 在 $x = 0$ 处可导且导数为 `0`，
    同时覆盖「可导性」与「导数值」两层含义；这与仓库中使用 `HasDerivAt`
    陈述「求某点导数」的风格一致（见 `y2023_fall/p1` 的 1-6、`y2024_fall/p1`
    的 1-2 与 1-5）。
  - 取舍说明：单独写 `deriv f 0 = 0` 虽也与结论一致，但 Mathlib 的全局导数
    `deriv` 在不可导点按约定返回 `0`，因此 `deriv f 0 = 0` 单独并不保证 $f$ 在
    $0$ 处可导，弱于「$f'(0)$ 存在且等于 $0$」的通常含义。`HasDerivAt f 0 0`
    蕴含 `deriv f 0 = 0`（当可导时 `deriv` 与导数重合），故不另加冗余的
    `deriv f 0 = 0` 合取项。
  - 数值算得 $f'(0)=0$：由定义 $(f(h)-f(0))/h = h\sin(1/h)\to 0$（$h\to0$），
    这里只陈述结论，不在此处写证明。
- 3-2「导函数 $f'(x)$ 在 $x = 0$ 处不连续」：
  - 用 `¬ ContinuousAt (deriv f) (0 : ℝ)` 编码。
  - 这里 `deriv f : ℝ → ℝ` 是 Mathlib 的全局导数函数（`fun x => deriv f x`），
    即题面所说的「导函数 $f'(x)$」。`ContinuousAt (deriv f) 0` 按定义是
    `Tendsto (deriv f) (𝓝 0) (𝓝 (deriv f 0))`，其否定即导函数在 $x = 0$
    处不连续，忠实表达原题结论。
  - 关于 `deriv` 的约定：`deriv f` 在 $f$ 不可导的点按 Mathlib 约定取 `0`；
    但本题中 $f$ 在 $\mathbb{R}$ 上处处可导（$x \ne 0$ 处由乘积/链式法则，
    $x = 0$ 处由 3-1 的 `HasDerivAt`），因此在每一点都有
    `deriv f x = f'(x)`，`deriv` 的总定义不会引入偏差。
  - 直接由定义，对 $x \ne 0$ 有 $f'(x) = 2x\sin\frac1x - \cos\frac1x$，
    当 $x \to 0$ 时 $\cos\frac1x$ 振荡无极限，故确实不连续；同样只陈述不证明。
- 记号的边界与陷阱：
  - `autoImplicit = false`，所有变量均显式标注类型（如 `(x : ℝ)`、`(0 : ℝ)`）；
    `f : ℝ → ℝ` 由 `defs.lean` 给出，`HasDerivAt f 0 0` 中的两个 `0` 按
    `HasDerivAt` 的类型被推断为实数 `0`。
  - 分段条件的边界 $x = 0$：`defs.lean` 用显式 `if x = 0 then 0 else …` 处理，
    与题面 $x = 0$ 时 $f(x) = 0$ 一致；同时注意 Lean 中 `1 / 0 = 0`、
    `Real.sin 0 = 0`，即便第二分支在 $x = 0$ 处也恰为 `0`，命题不依赖这一巧合。
  - `Real.sin (1 / x)` 在 $x = 0$ 处的值按总除法取 `Real.sin 0 = 0`，
    但题面在 $x = 0$ 处走的是显式分支，故不存在「$1/x$ 在 $0$ 处无定义」的遗漏。
  - `p3_stmt` 为 3-1 与 3-2 两个小问结论的合取。
-/

/-- 3-1：求 $f'(0)$ 的值，结论为 $f'(0) = 0$。

编码为 `HasDerivAt f 0 0`，即 $f$ 在 $x = 0$ 处可导且导数为 `0`
（同时断言可导性与导数值，避免单用 `deriv f 0 = 0` 在不可导点默认取 `0`
所造成的弱化；见模块文档）。 -/
abbrev p3_1_stmt : Prop :=
  HasDerivAt f 0 0

/-- 3-2：证明导函数 $f'(x)$ 在 $x = 0$ 处不连续。

编码为 `¬ ContinuousAt (deriv f) (0 : ℝ)`，其中 `deriv f : ℝ → ℝ` 是 Mathlib
的全局导数函数，即题面中的导函数 $f'(x)$；本题中 $f$ 处处可导，
`deriv f` 与通常的 $f'$ 一致（见模块文档）。 -/
abbrev p3_2_stmt : Prop :=
  ¬ ContinuousAt (deriv f) (0 : ℝ)

/-- 第 3 题合取命题：3-1 与 3-2 两个小问的结论同时成立。 -/
abbrev p3_stmt : Prop := p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma101a.midterm.y2024_fall.p3
