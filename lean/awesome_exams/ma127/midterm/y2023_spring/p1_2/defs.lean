module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_2

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-2 的给定对象

题面曲线
$$\mathbf r(t)=\frac23 t^{3/2}\,\mathbf i
  +\frac23(2-t)^{3/2}\,\mathbf j+(t-1)\,\mathbf k,
  \qquad \frac14\le t\le\frac12.$$
其速度为
$$\mathbf r'(t)=(\sqrt t,\,-\sqrt{2-t},\,1),$$
故速率
$$|\mathbf r'(t)|=\sqrt{t+(2-t)+1}=\sqrt3.$$
-/

/-- 第 1-2 题曲线在参数 $t$ 处的速率
$|\mathbf r'(t)|=\sqrt{t+(2-t)+1}$（在 $[1/4,1/2]$ 上恒为 $\sqrt3$）。 -/
noncomputable def speed12 (t : ℝ) : ℝ :=
  Real.sqrt (t + (2 - t) + 1)

end

end awesome_exams.ma127.midterm.y2023_spring.p1_2
