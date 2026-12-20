module

public import awesome_exams.ma117.final.y2019_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_4

open Filter
open scoped Topology

@[expose] public section

/-!
# 第 2(4) 题（选择题，正确选项 A）

题面：$f(x)=\frac{\ln|x|}{|x-1|}\sin x$ 有 $1$ 个可去间断点（$x=0$）
和 $1$ 个跳跃间断点（$x=1$），其他点连续（选项 A）。
-/

/-- 第 2(4) 题命题（选项 A）：$f$ 在 $0$ 处有有限极限 $0$（可去间断点），
在 $1$ 处左右极限分别为 $-\sin1$ 与 $\sin1$ 且二者不等（跳跃间断点），其余点连续。 -/
abbrev p2_4_stmt : Prop :=
  Tendsto choice24 (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    Tendsto choice24 (𝓝[<] (1 : ℝ)) (𝓝 (-Real.sin 1)) ∧
    Tendsto choice24 (𝓝[>] (1 : ℝ)) (𝓝 (Real.sin 1)) ∧
    -Real.sin 1 ≠ Real.sin 1 ∧
    (∀ x : ℝ, x ≠ 0 → x ≠ 1 → ContinuousAt choice24 x)

end

end awesome_exams.ma117.final.y2019_fall.p2_4
