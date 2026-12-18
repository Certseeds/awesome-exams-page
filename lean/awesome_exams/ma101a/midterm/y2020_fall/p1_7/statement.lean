module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_7

@[expose] public section

/-!
# MA101a 2020 秋 期中 第 1-7 题（判断题）

原题面：若函数 $f, g$ 均在区间 $I$ 上一致连续，且对任意 $x \in I$ 均有
$|g(x)| > 1$，则 $\frac{f}{g}$ 也在区间 $I$ 上一致连续。

该断言为**假**。反例：取区间 $I = \mathbb{R}$，$f(x) = x$，
$g(x) = 3 + \sin x$。
- $f(x) = x$ 在 $\mathbb{R}$ 上一致连续（事实上是 $1$-Lipschitz 的）；
- $g(x) = 3 + \sin x$ 在 $\mathbb{R}$ 上一致连续（其导数 $\cos x$ 有界，
  故 $g$ 是 $1$-Lipschitz 的），且对一切 $x \in \mathbb{R}$ 有
  $g(x) \ge 3 - 1 = 2 > 1$，即 $|g(x)| > 1$；
- 但 $h(x) = \frac{f(x)}{g(x)} = \frac{x}{3 + \sin x}$ 在 $\mathbb{R}$ 上
  **不**一致连续：取 $x_n = 2\pi n$，$y_n = 2\pi n + \frac{1}{n}$
  （$n \ge 1$），则 $|x_n - y_n| = \frac{1}{n} \to 0$，而
  $$
  h(y_n) - h(x_n)
  = \frac{2\pi n + 1/n}{3 + \sin(1/n)} - \frac{2\pi n}{3}
  = \frac{3/n - 2\pi n \sin(1/n)}{3\,\bigl(3 + \sin(1/n)\bigr)}
  \longrightarrow -\frac{2\pi}{9} \ne 0,
  $$
  故 $|h(y_n) - h(x_n)| \to \frac{2\pi}{9} \ne 0$，一致连续性不成立。
注意题面没有“$f, g$ 有界”的隐藏前提，此反例亦满足 $f$ 无界。

因此本命题形式化原全称断言的**否定**，即存在反例；等价地，
“对任意区间 $I$ 与函数 $f, g$，若 $f, g$ 在 $I$ 上一致连续且对任意
$x \in I$ 有 $|g(x)| > 1$，则 $f/g$ 在 $I$ 上一致连续”不成立。

形式化约定：
- 函数取 `f g : ℝ → ℝ`；
- “$I$ 是区间” 写成 `Convex ℝ I`：实数集的凸子集恰为区间，涵盖空集、单点、
  开区间、闭区间、半开区间以及有界、无界区间；
- “$f$ 在 $I$ 上一致连续” 写成 `UniformContinuousOn f I`（Mathlib 定义），
  $g$ 同理；
- “对任意 $x \in I$ 均有 $|g(x)| > 1$” 写成 `∀ x ∈ I, 1 < |g x|`；
- “$\frac{f}{g}$ 在 $I$ 上一致连续” 写成
  `UniformContinuousOn (fun x => f x / g x) I`。由于对 $x \in I$ 有
  $|g(x)| > 1 > 0$，故 $g$ 在 $I$ 上无零点，除法在该处与通常意义一致；
- 量词与条件均按题面字面保留，未添加“$f, g$ 有界”等额外假设。
-/

/-- 第 1-7 题（判断题，答案“错”）：原全称断言

“对任意区间 $I \subseteq \mathbb{R}$ 与函数 $f, g : \mathbb{R} \to \mathbb{R}$，
若 $f$ 与 $g$ 均在 $I$ 上一致连续，且对任意 $x \in I$ 有 $|g(x)| > 1$，
则 $\frac{f}{g}$ 也在 $I$ 上一致连续”

不成立；等价地，存在区间 `I` 与函数 `f, g`，使 `f, g` 均在 `I` 上一致连续、
对任意 `x ∈ I` 有 `1 < |g x|`，但 `fun x => f x / g x` 在 `I` 上不一致连续。
反例可取 $I = \mathbb{R}$、$f(x) = x$、$g(x) = 3 + \sin x$。 -/
abbrev p1_7_stmt : Prop :=
  ¬ (∀ (I : Set ℝ) (f g : ℝ → ℝ),
      Convex ℝ I →
        UniformContinuousOn f I →
          UniformContinuousOn g I →
            (∀ x ∈ I, 1 < |g x|) →
              UniformContinuousOn (fun x => f x / g x) I)

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_7
