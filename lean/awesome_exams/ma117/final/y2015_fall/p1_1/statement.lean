module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2015 秋 期末 选择题 1-1

原题面：设 $\lim_{x \to x_0} f(x)$ 存在，$\lim_{x \to x_0} g(x)$ 不存在，则
- (A) $\lim_{x \to x_0} f(x)g(x)$ 必不存在；
- (B) $\lim_{x \to x_0} f(x)g(x)$ 必存在；
- (C) $\lim_{x \to x_0}[f(x)+g(x)]$ 必不存在；
- (D) $\lim_{x \to x_0}[f(x)+g(x)]$ 必存在。

正确选项为 **(C)**：若 $f+g$ 与 $f$ 的极限均存在（为有限实数），则
$g=(f+g)-f$ 的极限也存在，与题设矛盾。故 $f+g$ 的极限必不存在。

其余选项均不必然成立：
- (A) 反例：$f\equiv 0$，$g(x)=1/x$（$x_0=0$），则 $fg\equiv 0$ 极限存在；
- (B) 反例：$f\equiv 1$，$g(x)=1/x$（$x_0=0$），则 $fg=1/x$ 极限不存在；
- (D) 由 (C) 直接为假。

形式化约定：
- $x_0$ 取有限实数；$x\to x_0$ 用去心邻域 `𝓝[≠] x₀` 编码；
- “极限存在”按数学分析含义理解为存在有限实数极限，即存在 `L : ℝ` 使
  `Tendsto ... (𝓝[≠] x₀) (𝓝 L)`；
- 命题断言：选项 (C) 成立（$f+g$ 必不存在有限极限，从而直接排除 (D)），同时证伪
  选项 (A) 与选项 (B)。
-/

/-- 第 1-1 题（正确选项 C）：在题设下，(C) $f+g$ 在 $x_0$ 处必无有限极限，
且 (A)「$fg$ 必无有限极限」与 (B)「$fg$ 必有有限极限」均不必然成立。 -/
abbrev p1_1_stmt : Prop :=
  (∀ (f g : ℝ → ℝ) (x₀ Lf : ℝ),
    Tendsto f (𝓝[≠] x₀) (𝓝 Lf) →
    (¬ ∃ Lg : ℝ, Tendsto g (𝓝[≠] x₀) (𝓝 Lg)) →
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => f x + g x) (𝓝[≠] x₀) (𝓝 L)) ∧
  ¬ (∀ (f g : ℝ → ℝ) (x₀ Lf : ℝ),
    Tendsto f (𝓝[≠] x₀) (𝓝 Lf) →
    (¬ ∃ Lg : ℝ, Tendsto g (𝓝[≠] x₀) (𝓝 Lg)) →
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ => f x * g x) (𝓝[≠] x₀) (𝓝 L)) ∧
  ¬ (∀ (f g : ℝ → ℝ) (x₀ Lf : ℝ),
    Tendsto f (𝓝[≠] x₀) (𝓝 Lf) →
    (¬ ∃ Lg : ℝ, Tendsto g (𝓝[≠] x₀) (𝓝 Lg)) →
    ∃ L : ℝ, Tendsto (fun x : ℝ => f x * g x) (𝓝[≠] x₀) (𝓝 L))

end

end awesome_exams.ma117.final.y2015_fall.p1_1
