module

public import awesome_exams.ma127.midterm.y2023_spring.p1_2.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_2

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2023 春 期中 选择题 1-2

原题面：曲线
$$\mathbf r(t)=\frac23 t^{3/2}\,\mathbf i
  +\frac23(2-t)^{3/2}\,\mathbf j+(t-1)\,\mathbf k,
  \qquad \frac14\le t\le\frac12$$
的弧长为
(A) $1/4$；(B) $\sqrt2/4$；(C) $\sqrt3/4$；(D) $1/2$。

答案：**(C) $\sqrt3/4$**。由 $\mathbf r'(t)=(\sqrt t,-\sqrt{2-t},1)$，
速率为 $|\mathbf r'(t)|=\sqrt{t+(2-t)+1}=\sqrt3$，故
$$L=\int_{1/4}^{1/2}\sqrt3\,dt=\frac{\sqrt3}{4}.$$

形式化约定：
- 速率函数 `speed12` 见 `defs.lean`，按 $|\mathbf r'(t)|$
  的平方分量和写法 $\sqrt{t+(2-t)+1}$ 给出（去根号后为 $\sqrt3$）；
- 命题用区间积分 `∫ t in (1/4)..(1/2), speed12 t` 断言弧长。
-/

/-- 第 1-2 题（正确选项 C）：所述曲线在 $[1/4,1/2]$ 上弧长为 $\sqrt3/4$。 -/
abbrev p1_2_stmt : Prop :=
  ∫ t in ((1 : ℝ) / 4)..((1 : ℝ) / 2), speed12 t = Real.sqrt 3 / 4

end

end awesome_exams.ma127.midterm.y2023_spring.p1_2
