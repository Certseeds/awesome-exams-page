module

public import awesome_exams.ma127.final.y2022_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_2

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-2

题面：设
$f(x,y)=y^2\sin\frac{1}{x^2+y^2}$（$(x,y)\ne(0,0)$），$f(0,0)=0$。
下列哪个说法是错误的？

- (A) $f(x,y)$ 在 $(0,0)$ 连续
- (B) $f_x(0,0)$ 存在
- (C) $f_y(0,0)$ 存在
- (D) $f_x(x,y)$ 在 $(0,0)$ 连续

正确选项为 (D)。事实上 (A)(B)(C) 均成立，而
$\partial_x f(x,y)=-\dfrac{2xy^2}{(x^2+y^2)^2}\cos\dfrac{1}{x^2+y^2}$
沿 $y=x$ 无界振荡，故 $f_x$ 在原点不连续。
命题把“唯一错误说法为 (D)”形式化为 (A)(B)(C) 成立且 (D) 不成立。
-/

/-- 1-2 题：正确说法为 (A)(B)(C)，错误说法为 (D)。 -/
abbrev p1_2_stmt : Prop :=
  ContinuousAt f ((0 : ℝ), (0 : ℝ)) ∧
    partialDerivExistsX f ((0 : ℝ), (0 : ℝ)) ∧
    partialDerivExistsY f ((0 : ℝ), (0 : ℝ)) ∧
    ¬ ContinuousAt (partialX f) ((0 : ℝ), (0 : ℝ))

end

end awesome_exams.ma127.final.y2022_spring.p1_2
