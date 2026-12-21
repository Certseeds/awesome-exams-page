module

public import awesome_exams.ma127.final.y2025_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_2

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-2

题面：设 $f(x,y)$ 在全平面有定义且 $f_x(x,y)<0$、$f_y(x,y)>0$。
下列哪个条件保证 $f(x_1,y_1)<f(x_2,y_2)$？

- (A) $x_1<x_2,\ y_1<y_2$；
- (B) $x_1<x_2,\ y_1>y_2$；
- (C) $x_1>x_2,\ y_1<y_2$；
- (D) $x_1>x_2,\ y_1>y_2$。

独立核算：$f_x<0$ 表示固定 $y$ 时沿 $x$ 增加 $f$ 严格减少；
$f_y>0$ 表示固定 $x$ 时沿 $y$ 增加 $f$ 严格增加。
由一元中值定理，当 $x_1>x_2$ 时
$f(x_1,y_1)<f(x_2,y_1)$；再由 $y_1<y_2$ 得
$f(x_2,y_1)<f(x_2,y_2)$，故 (C) 恒成立。
取 $f(x,y)=y-x$（满足 $f_x=-1<0$、$f_y=1>0$）可验证
(A)、(B)、(D) 均不必成立。正确选项为 (C)。
-/

/-- 1-2 题：选项 (C) 恒成立，而 (A)(B)(D) 均不必然成立。 -/
abbrev p1_2_stmt : Prop :=
  OptionC12 ∧ ¬ OptionA12 ∧ ¬ OptionB12 ∧ ¬ OptionD12

end

end awesome_exams.ma127.final.y2025_spring.p1_2
