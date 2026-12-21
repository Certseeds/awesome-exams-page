module

public import awesome_exams.ma127.final.y2024_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_1

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-1

题面：设 $f$ 的偏导数 $f_x,f_y$ 在 $P_0(x_0,y_0)$ 处都存在，则下列哪项必然正确？

- (A) $f$ 在 $P_0$ 连续；
- (B) $f$ 在 $P_0$ 不一定连续，但
  $\lim_{(x,y)\to(x_0,y_0)} f(x,y)$ 存在；
- (C) $f$ 在 $P_0$ 的所有方向导数都存在；
- (D) 以上说法均不正确。

独立核算与说明：正确选项为 (D)。反例
$f(x,y)=\dfrac{xy}{x^2+y^2}$（原点处取值 $0$）在原点两偏导数均为 $0$：
沿坐标轴的切片恒为 $0$。但沿 $y=x$ 有 $f(x,x)=1/2$，故不连续、
二重极限不存在；沿方向 $(1,1)/\sqrt2$ 的切片在 $t=0$ 为 $0$、在 $t\ne0$
恒为 $1/2$，故该方向导数不存在。因此 (A)(B)(C) 均不必成立。

形式化口径：选项 (B) 中的“不一定连续”是元层面说明，这里把其可判定的
数学断言“极限存在”编码为 `OptionB11`；命题断言三个普遍断言全部不成立。
-/

/-- 1-1 题：三个选项的普遍断言均不成立（正确选项为 (D)）。 -/
abbrev p1_1_stmt : Prop :=
  ¬ OptionA11 ∧ ¬ OptionB11 ∧ ¬ OptionC11

end

end awesome_exams.ma127.final.y2024_spring.p1_1
