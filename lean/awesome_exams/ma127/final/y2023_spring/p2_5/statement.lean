module

public import awesome_exams.ma127.final.y2023_spring.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_5

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-5

题面：$\int_{0}^{1}\int_{x}^{1} x e^{-y^{3}}\,dy\,dx=$
$\underline{\quad\quad\quad}$。

独立计算：交换积分次序，
$$\int_0^1\!\int_x^1 x e^{-y^3}\,dy\,dx
=\int_0^1\!\int_0^y x e^{-y^3}\,dx\,dy
=\int_0^1 \frac{y^2}{2}e^{-y^3}\,dy
=-\frac16 e^{-y^3}\Big|_0^1
=\frac16(1-e^{-1}).$$
-/

/-- 2-5 题：该累次积分为 $\frac16(1-e^{-1})$。 -/
abbrev p2_5_stmt : Prop :=
  integral25 = (1 - Real.exp (-1)) / 6

end

end awesome_exams.ma127.final.y2023_spring.p2_5
