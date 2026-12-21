module

public import awesome_exams.ma127.final.y2020_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p2_2

@[expose] public section

/-!
# MA127 2020 春 期末 2-2（选择题）

原题面：下列哪一个函数在补充定义 $f(0,0)=0$ 后在 $(0,0)$ 处两个偏导数都存在？
(A) $\dfrac{xy}{x^2+y^2}$
(B) $\dfrac{x^2-y^2}{x^2+y^2}$
(C) $\sqrt{x^2+y^2}\sin\dfrac1{x^2+y^2}$
(D) $\dfrac{x^4+y^2}{x^2+y^2}$

正确选项：(A)。

验证：
- (A)：$f(x,0)=0$、$f(0,y)=0$，故两个偏导数均为 $0$，都存在；
- (B)：$f(x,0)=1$（$x\ne0$）而 $f(0,0)=0$，$f(x,0)$ 在 $0$ 处不连续，
  不可导；
- (C)：$f(x,0)=|x|\sin(1/x^2)$（$x\ne0$），差商
  $\dfrac{f(h,0)-f(0,0)}h=\operatorname{sgn}(h)\sin(1/h^2)$ 在 $h\to0$ 时振荡，
  极限不存在；
- (D)：$f(0,y)=1$（$y\ne0$）而 $f(0,0)=0$，关于 $y$ 的偏导数不存在。

命题断言 (A) 满足条件，而 (B)、(C)、(D) 均不满足（即唯一正确选项为 (A)）。
-/

/-- 第 2-2 题：在补充定义 $f(0,0)=0$ 后，四个候选中只有 (A) 在 $(0,0)$
处两个偏导数都存在。 -/
abbrev p2_2_stmt : Prop :=
  HasBothPartialDerivsAtOrigin2_2 optionA2_2 ∧
    ¬ HasBothPartialDerivsAtOrigin2_2 optionB2_2 ∧
    ¬ HasBothPartialDerivsAtOrigin2_2 optionC2_2 ∧
    ¬ HasBothPartialDerivsAtOrigin2_2 optionD2_2

end

end awesome_exams.ma127.final.y2020_spring.p2_2
