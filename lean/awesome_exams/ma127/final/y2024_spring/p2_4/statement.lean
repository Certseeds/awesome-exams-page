module

public import awesome_exams.ma127.final.y2024_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_4

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-4

题面：设
$f(x,y)=e^{\cos x^2}+x^3y^2+\ln\left(1+\sqrt{1+y^4}\right)$，
则 $f_{xy}=\underline{\quad\quad\quad}$。

独立核算：先对 $x$ 求偏导，
$$f_x=-2x\sin(x^2)e^{\cos(x^2)}+3x^2y^2,$$
（第三项与 $x$ 无关），再对 $y$ 求偏导，
第一项与 $y$ 无关，$3x^2y^2$ 对 $y$ 求导得 $6x^2y$，故
$$f_{xy}=6x^2y.$$
-/

/-- 2-4 题：对一切 $(x,y)$，$f_{xy}(x,y)=6x^2y$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ p : ℝ × ℝ, partialXY24 f24 p = 6 * p.1 ^ 2 * p.2

end

end awesome_exams.ma127.final.y2024_spring.p2_4
