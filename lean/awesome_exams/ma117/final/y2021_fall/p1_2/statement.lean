module

public import awesome_exams.ma117.final.y2021_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-2 题（选择题）

原题面：
$$f(x)=\begin{cases}
\dfrac{2+e^{1/x}}{1+e^{1/x}}, & x\ne 0,\\
0, & x=0,
\end{cases}$$
则 $x=0$ 是
(A) 跳跃间断点；(B) 可去间断点；(C) 无穷间断点；(D) 连续点。

正确选项：(A) 跳跃间断点。

命题 `p1_2_stmt` 断言右极限为 $1$、左极限为 $2$，且两极限值不等；
这正是跳跃间断点的定义（左右极限存在有限但不相等）。
-/

/-- 第 1-2 题：$x=0$ 为跳跃间断点，右极限 $1$，左极限 $2$。 -/
abbrev p1_2_stmt : Prop :=
  Tendsto f1_2 (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
  Tendsto f1_2 (𝓝[<] (0 : ℝ)) (𝓝 (2 : ℝ)) ∧
  (1 : ℝ) ≠ 2

end

end awesome_exams.ma117.final.y2021_fall.p1_2
