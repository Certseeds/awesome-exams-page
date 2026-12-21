module

public import awesome_exams.ma127.final.y2023_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_4

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-4

题面：$\lim\limits_{(x,y)\rightarrow(0,0)}
(1+\sin(xy))^{\frac{1}{x^{2}+y^{2}}}=$

- (A) 0
- (B) 1
- (C) $e$
- (D) 极限不存在

独立计算：沿 $y=0$ 有 $(1+0)^{1/x^2}=1\to1$；沿 $y=x$ 有
$(1+\sin x^2)^{1/(2x^2)}\to e^{1/2}$。两路径极限不同，
故极限不存在。正确选项为 (D)。
-/

/-- 1-4 题：该二元极限不存在。 -/
abbrev p1_4_stmt : Prop :=
  ¬ ∃ L : ℝ,
    Tendsto f14 (𝓝[≠] ((0 : ℝ), (0 : ℝ))) (𝓝 L)

end

end awesome_exams.ma127.final.y2023_spring.p1_4
