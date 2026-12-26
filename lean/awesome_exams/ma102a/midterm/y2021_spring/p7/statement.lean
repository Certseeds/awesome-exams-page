module

public import awesome_exams.ma102a.midterm.y2021_spring.p7.defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p7

@[expose] public section

/-- 第 7-1 题：对任意 $0<a<+\infty$，$f(x,y)=\sin(xy)$ 在 $D_a=\{x^2+y^2<a\}$ 上一致连续。
`UniformContinuousOn f s` 在 Mathlib 中定义为 `Tendsto (fun x => (f x.1, f x.2))
(𝓤 α ⊓ 𝓟 (s ×ˢ s)) (𝓤 β)`，在度量空间中等价于 `Metric.uniformContinuousOn_iff` 的
$\varepsilon$-$\delta$ 刻画。 -/
abbrev p7_1_stmt : Prop :=
  ∀ a : ℝ, 0 < a → UniformContinuousOn f (Da a)

/-- 第 7-2 题：$f(x,y)=\sin(xy)$ 在全平面 $\mathbb{R}^2$ 上不一致连续。 -/
abbrev p7_2_stmt : Prop :=
  ¬ UniformContinuous f

/-- 第 7 题总命题：`7-1` 与 `7-2` 的合取。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma102a.midterm.y2021_spring.p7
