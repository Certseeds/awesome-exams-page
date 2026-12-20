module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_2

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-2 的给定对象

题面定义
$$f(t)=\lim_{x\to+\infty}t\left(1+\frac1x\right)^{3tx}.$$
对固定 $t$，由 $(1+1/x)^x\to e$ 得该极限为 $t e^{3t}$；
这里将极限值函数记为 `f2_2`。
-/

/-- 第 2-2 题的极限值函数 $f(t)=t e^{3t}$。 -/
noncomputable def f2_2 (t : ℝ) : ℝ :=
  t * Real.exp (3 * t)

end

end awesome_exams.ma117.final.y2023_fall.p2_2
