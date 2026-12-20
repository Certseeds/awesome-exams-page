module

public import awesome_exams.ma117.final.y2019_fall.p2_2.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p2_2

@[expose] public section

/-!
# 第 2(2) 题（选择题，正确选项 B）

题面：对每个 $c>0$，方程 $x^3-6x^2+9x+c=0$ 恰有一个实根（选项 B）。
-/

/-- 第 2(2) 题命题：对任意 $c>0$，三次方程
$x^3-6x^2+9x+c=0$ 恰有一个实根。 -/
abbrev p2_2_stmt : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃! x : ℝ, x ^ 3 - 6 * x ^ 2 + 9 * x + c = 0

end

end awesome_exams.ma117.final.y2019_fall.p2_2
