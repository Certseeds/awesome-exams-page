module

public import awesome_exams.ma117.final.y2020_fall.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p7

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 7 题（计算题）

原题面：若 $y=\int_{x^2+1}^{2x^2+3}t\tan\sqrt{x+t}\,dt$，求 $\frac{dy}{dx}$。

命题 `p7_stmt` 给出 Leibniz 变限积分求导公式：
在 $x$ 满足 $\cos\sqrt{x+t}\ne0$ 对一切 $t\in[x^2+1,2x^2+3]$ 成立时，
$$
\frac{dy}{dx}
=4x(2x^2+3)\tan\sqrt{2x^2+3+x}
-2x(x^2+1)\tan\sqrt{x^2+1+x}
+\int_{x^2+1}^{2x^2+3}\frac{t}{2\sqrt{x+t}\cos^2\sqrt{x+t}}\,dt.
$$
说明：题面未指定定义域，而 $\tan\sqrt{x+t}$ 在 $\sqrt{x+t}=\frac\pi2+k\pi$ 处
有极点（使被积函数在区间上不连续/不可积）；故以“$\cos\sqrt{x+t}\ne0$ 在积分
区间上恒成立”作为公式成立的忠实条件，条件中另写明 $x+t>0$（实际上由
$t\ge x^2+1$ 自动成立）。公式含变限积分求导项，未进一步化简闭式。
-/

/-- 第 7 题：变限积分 $y$ 的导数公式（Leibniz 公式）。 -/
abbrev p7_stmt : Prop :=
  ∀ x : ℝ,
    (∀ t ∈ Set.Icc (x ^ 2 + 1) (2 * x ^ 2 + 3),
      0 < x + t ∧ Real.cos (Real.sqrt (x + t)) ≠ 0) →
    HasDerivAt y7
      (4 * x * (2 * x ^ 2 + 3) * Real.tan (Real.sqrt (2 * x ^ 2 + 3 + x)) -
      2 * x * (x ^ 2 + 1) * Real.tan (Real.sqrt (x ^ 2 + 1 + x)) +
      ∫ t in (x ^ 2 + 1)..(2 * x ^ 2 + 3),
        t / (2 * Real.sqrt (x + t) * (Real.cos (Real.sqrt (x + t))) ^ 2)) x

end

end awesome_exams.ma117.final.y2020_fall.p7
