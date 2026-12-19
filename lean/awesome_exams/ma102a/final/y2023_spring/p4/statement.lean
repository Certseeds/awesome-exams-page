module

public import awesome_exams.ma102a.final.y2023_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA102a 2023 春 期末 第 4 题

原题面：计算曲线积分 $\int_L x^2y\,dx+x^3\,dy$，其中曲线 $L$ 为
$x^3+y^3=1$ 在第一象限中的部分，从 $(1,0)$ 到 $(0,1)$。

形式化约定：

- 曲线按 $y\in[0,1]$ 参数化为 $(x_4(y),y)$，方向从 $(1,0)$ 到 $(0,1)$；
  积分按参数化公式定义（见 `defs.lean`）。
- 命题为积分值等于 $\frac12$。
-/

/-- 第 4 题：$\int_L x^2y\,dx+x^3\,dy=\frac12$。 -/
abbrev p4_stmt : Prop :=
  lineIntegral4 = 1 / 2

end

end awesome_exams.ma102a.final.y2023_spring.p4
