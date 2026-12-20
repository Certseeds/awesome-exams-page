module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_4

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-4 的给定对象

被积函数 $x^2\sqrt{a^2-x^2}$。按通常参数约定 $a>0$，积分区间为 $[0,a]$，
此时根号内非负。
-/

/-- 第 2-4 题的被积函数 $x^2\sqrt{a^2-x^2}$。 -/
noncomputable def integrand2_4 (a x : ℝ) : ℝ :=
  x ^ 2 * Real.sqrt (a ^ 2 - x ^ 2)

end

end awesome_exams.ma117.final.y2023_fall.p2_4
