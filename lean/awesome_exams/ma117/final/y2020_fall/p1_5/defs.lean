module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_5

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-5 题（选择题）的给定对象

原题面：反常积分 $\int_0^{+\infty}\frac{\arctan(x^2)}{x^k}\,dx$ 收敛时，
常数 $k$ 应满足（ ）。
选项：(A) $k<1$，(B) $k>3$，(C) $1<k<2$，(D) $1<k<3$。

答案：(D) $1<k<3$。

推理：
- $x\to0^+$ 时 $\arctan(x^2)\sim x^2$，被积函数 $\sim x^{2-k}$，
  在 $0$ 附近可积当且仅当 $2-k>-1$，即 $k<3$；
- $x\to+\infty$ 时 $\arctan(x^2)\to\frac{\pi}{2}$，被积函数 $\sim\frac{\pi}{2}x^{-k}$，
  在 $+\infty$ 处可积当且仅当 $k>1$。
- 被积函数在 $(0,+\infty)$ 上恒正，故反常积分收敛当且仅当它在 $(0,+\infty)$ 上
  Lebesgue 可积（`MeasureTheory.IntegrableOn`）。
-/

/-- 第 1-5 题的被积函数 $\arctan(x^2)/x^k$。 -/
noncomputable def integrand1_5 (k x : ℝ) : ℝ :=
  Real.arctan (x ^ 2) / Real.rpow x k

end

end awesome_exams.ma117.final.y2020_fall.p1_5
