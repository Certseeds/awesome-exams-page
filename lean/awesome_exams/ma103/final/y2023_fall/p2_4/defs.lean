module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_4

@[expose] public section

/-- 第 2-4 题由 $x_0 = 0$、$x_1 = 1$ 与 $x_n = 2x_{n-1} + x_{n-2}$（$n \ge 2$）定义的数列。 -/
def seq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * seq (n + 1) + seq n

end

end awesome_exams.ma103.final.y2023_fall.p2_4
