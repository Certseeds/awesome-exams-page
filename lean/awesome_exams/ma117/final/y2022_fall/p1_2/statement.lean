module

public import awesome_exams.ma117.final.y2022_fall.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_2

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-2 题（选择题）

原题面：设 $f(x)=\dfrac{\tan x}{|x|\left(x-\frac{\pi}{2}\right)^4}$。
下列哪个判断一定正确？
(A) $f$ 在 $x=0$ 连续且 $x=\frac\pi2$ 为跳跃间断点；
(B) $x=0$ 为跳跃间断点且 $f$ 在 $x=\frac\pi2$ 连续；
(C) $x=0$ 为无穷间断点且 $x=\frac\pi2$ 为振荡间断点；
(D) $x=0$ 为跳跃间断点且 $x=\frac\pi2$ 为无穷间断点。

正确选项：(D)。

命题 `p1_2_stmt` 精确断言：
- $f$ 在 $x=0$ 处左右极限分别为 $-16/\pi^4$ 与 $16/\pi^4$，从而为跳跃间断点；
- $f$ 在 $x=\pi/2$ 处左极限为 $+\infty$、右极限为 $-\infty$，从而为无穷间断点。
-/

/-- 第 1-2 题：$f$ 在 $x=0$ 为跳跃间断点，在 $x=\pi/2$ 为无穷间断点
（对应选项 (D)），并给出全部单侧极限。 -/
abbrev p1_2_stmt : Prop :=
  IsJumpDiscontinuityAt1_2 f1_2 0 ∧
    IsInfiniteDiscontinuityAt1_2 f1_2 (Real.pi / 2) ∧
    Tendsto f1_2 (𝓝[<] 0) (𝓝 (-(16 / Real.pi ^ 4))) ∧
    Tendsto f1_2 (𝓝[>] 0) (𝓝 (16 / Real.pi ^ 4)) ∧
    Tendsto f1_2 (𝓝[<] (Real.pi / 2)) atTop ∧
    Tendsto f1_2 (𝓝[>] (Real.pi / 2)) atBot

end

end awesome_exams.ma117.final.y2022_fall.p1_2
