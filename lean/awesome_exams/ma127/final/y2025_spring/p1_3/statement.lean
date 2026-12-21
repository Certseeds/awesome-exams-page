module

public import awesome_exams.ma127.final.y2025_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_3

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-3

题面：
$$\int_{-1}^{0}\int_{-x}^{2-x^{2}}(1-xy)\,dy\,dx
 +\int_{0}^{1}\int_{x}^{2-x^{2}}(1-xy)\,dy\,dx=?$$

- (A) $\frac{7}{3}$；
- (B) $\frac{7}{6}$；
- (C) $\frac{5}{3}$；
- (D) $\frac{5}{6}$。

独立核算：两部分合起来是区域
$-1\le x\le1,\ |x|\le y\le 2-x^2$ 上的二重积分。
区域关于 $y$ 轴对称而 $xy$ 关于 $x$ 为奇函数，故 $\iint xy\,dx\,dy=0$，
从而原积分等于该区域的面积：
$$2\int_0^1 (2-x^2-x)\,dx
 =2\left(2-\frac13-\frac12\right)=\frac{7}{3}.$$
正确选项为 (A)。
-/

/-- 1-3 题：两个累次积分之和等于 $\frac{7}{3}$（选项 (A)）。 -/
abbrev p1_3_stmt : Prop :=
  integral13 = 7 / 3

end

end awesome_exams.ma127.final.y2025_spring.p1_3
