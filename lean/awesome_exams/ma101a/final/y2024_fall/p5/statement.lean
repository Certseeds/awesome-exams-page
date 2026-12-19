module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 5 题（导函数左极限的上极限为无穷）

原题面：设 $f$ 在 $(a,b)$ 上可导，且 $\displaystyle \lim_{x\to b^-} f(x)=+\infty$，证明：
$$\limsup_{x\to b^-} f'(x)=+\infty.$$

形式化约定：

- 前提：$a<b$；`∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x`；
  左极限写成 `Tendsto f (𝓝[Set.Ioo a b] b) atTop`（在 $(a,b)$ 内沿 $x\to b^-$ 趋于 $+\infty$）。
- 结论 `limsup_{x\to b^-} f'(x) = +∞` 展开为“$f'$ 在每个左邻域 $(b-\delta,b)\cap(a,b)$
  内无上界”：`∀ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ x ∈ Set.Ioo (b - δ) b ∩ Set.Ioo a b, M < deriv f x`。
  这与扩展实数中 $\limsup$ 为 $+\infty$ 的邻域刻画等价。
- 注意 `deriv f` 在 Mathlib 中为总函数（不可导处取 `0`）；命题在 $x\in(a,b)$ 上取点，
  该处由前提知可导，与真实导数一致。
-/

/-- 第 5 题：若 $f$ 在 $(a,b)$ 上可导且当 $x\to b^-$ 时 $f(x)\to+\infty$，
则 $f'$ 在 $b$ 的左邻域内无上界，即 $\limsup_{x\to b^-} f'(x)=+\infty$。 -/
abbrev p5_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ),
    a < b →
    (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) →
    Tendsto f (𝓝[Set.Ioo a b] b) atTop →
    ∀ M : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ x ∈ Set.Ioo (b - δ) b ∩ Set.Ioo a b, M < deriv f x

end

end awesome_exams.ma101a.final.y2024_fall.p5
