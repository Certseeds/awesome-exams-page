module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma101a.midterm.y2022_fall.p4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA101a 2022 秋 期中 第 4 题（证明题：非负连续函数的最大值）

原题面：设函数 $f$ 在开区间 $(a,b)$ 上连续且非负，满足
$\lim_{x\to a^+} f(x)=0$、$\lim_{x\to b^-} f(x)=0$。
证明：存在 $\xi\in(a,b)$，使得 $f(\xi)\ge f(x)$ 对任意 $x\in(a,b)$ 成立。

形式化约定：
- `a b : ℝ`，`a < b`；`f : ℝ → ℝ`；
- “在 $(a,b)$ 上连续” `ContinuousOn f (Set.Ioo a b)`；“非负” `∀ x ∈ Set.Ioo a b, 0 ≤ f x`；
- 端点极限：`Tendsto f (𝓝[>] a) (𝓝 0)`（右极限 $x\to a^+$）、
  `Tendsto f (𝓝[<] b) (𝓝 0)`（左极限 $x\to b^-$）；
- 结论 “存在 ξ 使 f(ξ) 最大” 写成
  `∃ ξ ∈ Set.Ioo a b, ∀ x ∈ Set.Ioo a b, f x ≤ f ξ`（严格开区间；ξ 不在端点）。
- 非负性必要：若去掉，$f(x)=-(x-a)(b-x)$ 在 $(a,b)$ 为负、端点极限 0，但上确界 0 不取到。
- 命题为真：由端点极限 0 与连续性，可延拓为 $[a,b]$ 上连续函数（$f(a)=f(b)=0$），
  紧区间上取到最大值；或直接用非负与端点极限构造闭区间上的最大点并排除端点。
-/

/-- 第 4 题命题：在开区间上连续、非负且两端极限为 0 的函数必在开区间内取到最大值。 -/
abbrev p4_stmt : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (f : ℝ → ℝ),
    ContinuousOn f (Set.Ioo a b) →
    (∀ x ∈ Set.Ioo a b, 0 ≤ f x) →
    Tendsto f (𝓝[>] a) (𝓝 0) →
    Tendsto f (𝓝[<] b) (𝓝 0) →
    ∃ ξ ∈ Set.Ioo a b, ∀ x ∈ Set.Ioo a b, f x ≤ f ξ

end

end awesome_exams.ma101a.midterm.y2022_fall.p4
