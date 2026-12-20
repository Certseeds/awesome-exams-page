module

public import awesome_exams.ma117.final.y2022_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_3

open Filter
open scoped Topology

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-3 题（选择题）

原题面：曲线 $y=e^{\frac1x}\arctan\dfrac{x^2+x+1}{(x-1)(x+2)}$ 的渐近线条数为
(A) 1，(B) 2，(C) 3，(D) 4。

正确选项：(B) 2。

命题 `p1_3_stmt` 断言：
- $x\to\pm\infty$ 时 $f(x)\to\frac\pi4$（水平渐近线 $y=\frac\pi4$）；
- 仅有 $x=0$ 是铅直渐近线；
- 唯一非铅直渐近线是 $m=0,b=\frac\pi4$，即不存在 $m\ne0$ 的斜渐近线。

因此渐近线恰为两条：$x=0$ 与 $y=\frac\pi4$。
-/

/-- 第 1-3 题：曲线 $y=e^{1/x}\arctan\frac{x^2+x+1}{(x-1)(x+2)}$
恰有两条渐近线（$x=0$ 与 $y=\pi/4$，对应选项 (B)）。 -/
abbrev p1_3_stmt : Prop :=
  Tendsto f1_3 atTop (𝓝 (Real.pi / 4)) ∧
    Tendsto f1_3 atBot (𝓝 (Real.pi / 4)) ∧
    (∀ c : ℝ, IsVerticalAsymptoteAt1_3 f1_3 c ↔ c = 0) ∧
    (∀ m b : ℝ,
      IsSlantAsymptote1_3 f1_3 m b ↔ m = 0 ∧ b = Real.pi / 4)

end

end awesome_exams.ma117.final.y2022_fall.p1_3
