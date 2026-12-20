module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p1_4

@[expose] public section

/-!
# MA117 2019 秋 期末 第 1(4) 题

题面：若 $|f(x)|$ 在 $x=a$ 处连续，则 $(f(x))^2$ 在 $x=a$ 处也连续。

形式化约定：连续性使用 `ContinuousAt`；题面只给出 $|f|$ 在 $a$ 处连续，
不额外假设 $f$ 本身连续。
-/

/- 无额外题面对象；`ContinuousAt` 与绝对值均为 Mathlib 标准定义。 -/

end

end awesome_exams.ma117.final.y2019_fall.p1_4
