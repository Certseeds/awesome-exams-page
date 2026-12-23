module

public import Mathlib.Analysis.Calculus.Deriv.Basic


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2021_fall.p5

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2021 秋 期末 第 5 题（导数下极限）

原题面：设函数 $f$ 在 $(a,b)$ 上可导，且 $\lim_{x\to a^+}f(x)=+\infty$。证明
$\liminf_{x\to a^+}f'(x)=-\infty$。（注：早期识别稿曾作 $[a,b]$，已核对并校订为 $(a,b)$。）

形式化说明：

- 原题“$f$ 在闭区间 $[a,b]$ 上可导”与 $\lim_{x\to a^+}f(x)=+\infty$ 在端点 $a$ 处存在
  字面冲突：通常“在 $[a,b]$ 上可导”蕴含 $f$ 在 $a$ 右连续且右导数有限，从而 $f(x)$
  在 $x\to a^+$ 时不会趋于 $+\infty$（例如 $f(x)=1/(x-a)$ 在 $(a,b]$ 可导，但不在 $[a,b]$
  可导）。因此这里将可导性形式化为在开区间 $(a,b)$ 上可导
  `DifferentiableOn ℝ f (Set.Ioo a b)`，并显式加入 `a < b`。
- `Tendsto f (𝓝[>] a) atTop` 表示 $\lim_{x\to a^+}f(x)=+\infty$。
- 由于 `deriv f` 只在 $(a,b)$ 上有定义，结论“$\liminf_{x\to a^+}f'(x)=-\infty$”
  按以下等价条件形式化：
  $$\forall M:\mathbb R,\ \forall \delta>0,\ \exists x\in (a,a+\delta)\cap(a,b),\
    f'(x)<M,$$
  这正是 $f'$ 在 $a$ 的右极限下极限为 $-\infty$ 的表述。
-/

/-- 第 5 题：若 $f$ 在 $(a,b)$ 可导且 $x\to a^+$ 时 $f(x)\to+\infty$，
则对任意 $M$ 与 $\delta>0$，存在 $x\in(a,a+\delta)\cap(a,b)$ 使 $f'(x)<M$。 -/
abbrev p5_stmt : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), a < b →
    DifferentiableOn ℝ f (Set.Ioo a b) →
    Tendsto f (𝓝[>] a) atTop →
    ∀ M : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ x ∈ Set.Ioo a (a + δ) ∩ Set.Ioo a b, deriv f x < M

end

end awesome_exams.ma101a.final.y2021_fall.p5
