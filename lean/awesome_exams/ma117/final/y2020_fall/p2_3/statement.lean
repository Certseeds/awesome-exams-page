module

public import awesome_exams.ma117.final.y2020_fall.p2_3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-3 题（填空题）

原题面：函数 $f(x)=\sin^3 x$ 在 $[0,\pi]$ 上的平均值是
$\underline{\quad\quad}$。

答案：$\frac{4}{3\pi}$。

命题 `p2_3_stmt` 断言 $\frac1\pi\int_0^\pi\sin^3x\,dx=\frac4{3\pi}$；
其中定积分 $\int_0^\pi\sin^3x\,dx=\frac43$。
-/

/-- 第 2-3 题：$\sin^3x$ 在 $[0,\pi]$ 上的平均值为 $\frac4{3\pi}$。 -/
abbrev p2_3_stmt : Prop :=
  (∫ x in (0 : ℝ)..Real.pi, f2_3 x) / Real.pi = 4 / (3 * Real.pi)

end

end awesome_exams.ma117.final.y2020_fall.p2_3
