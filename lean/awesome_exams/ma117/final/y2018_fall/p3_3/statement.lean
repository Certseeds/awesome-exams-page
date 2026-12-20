module

public import awesome_exams.ma117.final.y2018_fall.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p3_3

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 选择题 3-3

原题面：Among the improper integrals below, $\underline{\quad\quad\quad}$
is convergent.
- (A) $\int_0^{+\infty}\dfrac{1}{\sqrt{1+x}}\,dx$；
- (B) $\int_1^{+\infty}\dfrac{\ln x}{x+x^2}\,dx$；
- (C) $\int_0^1\dfrac{1}{\sqrt{x}\sin x}\,dx$；
- (D) $\int_1^2\dfrac{1}{x(\ln x)^2}\,dx$。

正确选项为 **(B)**。

判断：
- (A) $\dfrac1{\sqrt{1+x}}\sim x^{-1/2}$（$x\to+\infty$），$p=1/2\le1$，发散；
- (B) $\dfrac{\ln x}{x+x^2}\sim\dfrac{\ln x}{x^2}$（$x\to+\infty$），
  而 $\int_1^{+\infty}x^{-2}\ln x\,dx$ 收敛，故 (B) 收敛
  （进一步可算得其值为 $\pi^2/12$）；
- (C) 当 $x\to0^+$ 时 $\sin x\sim x$，故被积函数
  $\dfrac{1}{\sqrt x\sin x}\sim x^{-3/2}$，发散；
- (D) 当 $x\to1^+$ 时 $\ln x\sim x-1$，令 $u=\ln x$ 得
  $\int_0^{\ln2}u^{-2}\,du$，发散。

形式化约定：

- 四个选项的被积函数 `integrandA`、`integrandB`、`integrandC`、`integrandD` 与
  反常积分收敛谓词 `ImproperConvergesAtTop`、`ImproperConvergesAtRight` 定义在
  `defs.lean` 中；
- 命题同时断言正确选项 (B) 收敛，以及其余三个选项 (A)、(C)、(D) 均发散。
-/

/-- 第 3-3 题（正确选项 B）：反常积分 (B) 收敛，而 (A)、(C)、(D) 均发散。 -/
abbrev p3_3_stmt : Prop :=
  ¬ ImproperConvergesAtTop integrandA 0 ∧
  ImproperConvergesAtTop integrandB 1 ∧
  ¬ ImproperConvergesAtRight integrandC 0 1 ∧
  ¬ ImproperConvergesAtRight integrandD 1 2

end

end awesome_exams.ma117.final.y2018_fall.p3_3
