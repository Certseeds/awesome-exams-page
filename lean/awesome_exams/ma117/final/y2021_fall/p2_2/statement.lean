module

public import awesome_exams.ma117.final.y2021_fall.p2_2.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 2-2 题（填空题）

原题面：函数 $f(x)=\cos^4 x$ 在 $[0,\pi]$ 上的平均值是
$\underline{\quad\quad\quad}$。

答案：$\dfrac38$。

命题 `p2_2_stmt` 断言
$\frac{1}{\pi}\int_0^\pi\cos^4x\,dx=\frac38$，
即 $\int_0^\pi\cos^4x\,dx=\frac{3\pi}{8}$。
-/

/-- 第 2-2 题：$\cos^4x$ 在 $[0,\pi]$ 上的平均值为 $3/8$。 -/
abbrev p2_2_stmt : Prop :=
  (∫ x in (0 : ℝ)..Real.pi, f2_2 x) / Real.pi = (3 / 8 : ℝ)

end

end awesome_exams.ma117.final.y2021_fall.p2_2
