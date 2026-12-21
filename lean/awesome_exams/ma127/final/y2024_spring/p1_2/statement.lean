module

public import awesome_exams.ma127.final.y2024_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_2

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-2

题面：函数 $f(x,y)=\arctan\dfrac{x}{y}$ 在点 $(0,1)$ 处的梯度是

- (A) $i$；
- (B) $-i$；
- (C) $j$；
- (D) $-j$。

独立计算：对 $y\ne0$，
$$f_x=\frac{1}{1+(x/y)^2}\cdot\frac1y=\frac{y}{x^2+y^2},\qquad
  f_y=\frac{1}{1+(x/y)^2}\cdot\left(-\frac{x}{y^2}\right)
     =-\frac{x}{x^2+y^2}.$$
在 $(0,1)$ 处 $f_x=1$、$f_y=0$，故梯度为 $(1,0)=i$，正确选项为 (A)。
-/

/-- 1-2 题：在 $(0,1)$ 处 $\nabla f=(1,0)=i$。 -/
abbrev p1_2_stmt : Prop :=
  grad12 ((0 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ))

end

end awesome_exams.ma127.final.y2024_spring.p1_2
