module

public import awesome_exams.ma117.final.y2022_fall.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p1_5

@[expose] public section

/-!
# MA117 2022 秋 期末 第 1-5 题（选择题）

原题面（经核对原卷为 $\int_0^x t f(t)\,dt$ 与 $F(0)=0$）：
设 $a<0<b$，$f$ 在 $(a,b)$ 上连续，定义
$$F(x)=\begin{cases}\dfrac{\int_0^x t f(t)\,dt}{x},&x\ne0,\\ 0,&x=0.\end{cases}$$
下列哪个说法一定正确？
(A) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 不连续；
(B) $F$ 在 $(a,b)$ 上可导且 $F'$ 在 $x=0$ 连续；
(C) $F$ 在 $(a,b)$ 上不可导且 $F$ 在 $x=0$ 连续；
(D) 以上说法都不对。

正确选项：(B)。

理由：$x\ne0$ 时 $F(x)=\frac1x\int_0^x tf(t)\,dt$ 由乘积法则与微积分基本定理可导，
$$F'(x)=\frac{x^2 f(x)-\int_0^x tf(t)\,dt}{x^2}=f(x)-\frac{1}{x^2}\int_0^x tf(t)\,dt.$$
由 $f$ 在 $0$ 连续，$\int_0^x tf(t)\,dt=\frac{x^2}{2}f(0)+o(x^2)$，故 $x\to0$ 时
$F(x)\to0=F(0)$、$F'(0)=\frac{f(0)}{2}$，且 $F'(x)\to f(0)-\frac{f(0)}{2}=\frac{f(0)}{2}=F'(0)$。
因此 $F$ 在 $(a,b)$ 上处处可导且 $F'$ 在 $x=0$ 连续，对一切满足条件的连续 $f$ 恒成立，
而 (A) 与 (C) 恒不成立。

命题 `p1_5_stmt` 写作对任意 $a<0<b$ 与任意在 $(a,b)$ 上连续的 $f$，
`(B)` 成立且 `(A)`、`(C)` 不成立的三元合取（等价于选项 (B) 被唯一选中）。
-/

/-- 第 1-5 题（正确选项 (B)）：对任意 $a<0<b$ 及任意在 $(a,b)$ 上连续的 $f$，
选项 (B) 成立，且选项 (A)、(C) 均不成立。 -/
abbrev p1_5_stmt : Prop :=
  ∀ a b : ℝ, a < 0 → 0 < b → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioo a b) →
    OptionB1_5 a b f ∧ ¬ OptionA1_5 a b f ∧ ¬ OptionC1_5 a b f

end

end awesome_exams.ma117.final.y2022_fall.p1_5
