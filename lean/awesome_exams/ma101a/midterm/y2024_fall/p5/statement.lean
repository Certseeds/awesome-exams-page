module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2024_fall.p5

@[expose] public section

/-!
# MA101a 2024 秋 期中 第 5 题（一致连续函数的倒数仍一致连续）

原题面（五、（本题满分 8 分））：

> 设函数 $f$ 在区间 $I$ 上一致连续，且对任意 $x \in I$ 均有 $|f(x)| > 1$。
> 证明：$\frac{1}{f(x)}$ 也在区间 $I$ 上一致连续。

本题为**真**命题，编码为全称蕴含命题：对任意区间 $I \subseteq \mathbb{R}$
与函数 $f : \mathbb{R} \to \mathbb{R}$，若 $f$ 在 $I$ 上一致连续且对任意
$x \in I$ 有 $|f(x)| > 1$，则 $x \mapsto \frac{1}{f(x)}$ 在 $I$ 上也一致连续。

形式化约定与编码理由：

- 「$I$ 是区间」写成 `Convex ℝ I`：实数集的凸子集恰为区间，涵盖开区间、
  闭区间、半开半闭区间、单点集、空集以及有界、无界区间，不必在题面未指定
  端点开闭情况时额外限定区间形状。空集或单点集上 `UniformContinuousOn`
  空洞成立，不影响全称命题。
- 「$f$ 在 $I$ 上一致连续」写成 `UniformContinuousOn f I`（Mathlib 定义）。
  `UniformContinuousOn f I` 只对 `I` 中的点对施加 $\varepsilon$-$\delta$
  条件（`∀ x ∈ I, ∀ y ∈ I, ...`）。
- 函数取总函数 `f : ℝ → ℝ`：原题只说「函数 $f$ 在区间 $I$ 上一致连续」，
  只约束 $f$ 在 $I$ 上的行为，未规定 $f$ 在 $I$ 外的取值或定义域。用总函数
  `ℝ → ℝ` 表示，并只在 `I` 上施加一致连续与 `|f| > 1` 条件，可避免人为
  引入定义域子类型 `I → ℝ` 或额外假设；`f` 在 `I` 外的取值不影响
  `UniformContinuousOn f I` 的真假。
- 「对任意 $x \in I$ 均有 $|f(x)| > 1$」写成
  `∀ x ∈ I, 1 < |f x|`（等价于 $|f(x)| > 1$）。
- 「$\frac{1}{f(x)}$ 在 $I$ 上一致连续」选用
  `UniformContinuousOn (fun x => 1 / f x) I`，其中 `1 / f x` 即 `(f x)⁻¹`，
  直接对应题面记号 $\frac{1}{f(x)}$。
- 分母非零说明：Lean 中实数除法是全函数（`1 / 0 = 0`），但在 `x ∈ I` 上
  由 `1 < |f x|` 可推出 `f x ≠ 0`，故 `1 / f x` 在该处正是通常的实数倒数，
  不存在除零之虞；且 `UniformContinuousOn` 只考察 `I` 中点的函数值，
  `I` 外若出现 `f x = 0` 也不影响结论。
- `autoImplicit = false`（见 `lakefile.toml`），所有变量均显式标注类型
  （`I : Set ℝ`、`f : ℝ → ℝ`）；`1 < |f x|` 中的 `1` 与 `1 / f x` 的
  `1` 由 `ℝ` 上的运算及 `|·|` 推断为实数。
- 技巧注记（不在此写证明）：由 $|f(x)| > 1$ 与 $|f(y)| > 1$ 可得
  $|f(x) f(y)| > 1$，从而
  $$
  \left|\frac{1}{f(x)} - \frac{1}{f(y)}\right|
  = \frac{|f(x) - f(y)|}{|f(x) f(y)|} \le |f(x) - f(y)|,
  $$
  于是 $f$ 在 $I$ 上的一致连续性直接传递给 $1/f$；题面条件 $|f(x)| > 1$
  远强于所需的「$f$ 在 $I$ 上无零点且有下界」。只陈述命题，不写证明。
-/

/-- 第 5 题（证明题，结论为真）：对任意区间 $I \subseteq \mathbb{R}$ 与函数
$f : \mathbb{R} \to \mathbb{R}$，若 $f$ 在 $I$ 上一致连续，且对任意 $x \in I$
均有 $|f(x)| > 1$，则 $\frac{1}{f(x)}$ 也在 $I$ 上一致连续。

编码为
`∀ (I : Set ℝ) (f : ℝ → ℝ), Convex ℝ I → UniformContinuousOn f I →
(∀ x ∈ I, 1 < |f x|) → UniformContinuousOn (fun x => 1 / f x) I`。
注意 Lean 中除法为全函数，但 `x ∈ I` 时 `1 < |f x|` 保证 `f x ≠ 0`，
故 `1 / f x` 与通常意义的倒数一致；`UniformContinuousOn` 亦只考察 `I`
上的点对。 -/
abbrev p5_stmt : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ),
    Convex ℝ I →
      UniformContinuousOn f I →
        (∀ x ∈ I, 1 < |f x|) →
          UniformContinuousOn (fun x => 1 / f x) I

end

end awesome_exams.ma101a.midterm.y2024_fall.p5
