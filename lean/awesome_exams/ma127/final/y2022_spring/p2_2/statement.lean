module

public import awesome_exams.ma127.final.y2022_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p2_2

open scoped Topology

@[expose] public section

/-!
# MA127 2022 春 期末 填空题 2-2

题面：$\displaystyle\lim_{(x,y)\to(0,0)}\frac{\sin(xy^2)}{x^2+y^2}=\underline{\quad}$。

答案为 $0$：由 $|\sin(xy^2)|\le |x|y^2$ 与 $y^2\le x^2+y^2$ 得
$\left|\frac{\sin(xy^2)}{x^2+y^2}\right|\le |x|\to0$。
-/

/-- 2-2 题：该二元极限为 $0$。 -/
abbrev p2_2_stmt : Prop :=
  Filter.Tendsto f22 (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ))

end

end awesome_exams.ma127.final.y2022_spring.p2_2
