module

public import awesome_exams.ma117.final.y2021_fall.p7.defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p7

open MeasureTheory

@[expose] public section

/-!
# MA117 2021 秋 期末 第 7 题（计算题）

原题面：求使反常积分
$$\int_0^{\infty}\frac{e^{-x}}{x^p}\,dx$$
收敛的所有 $p$ 值。

答案：$p<1$。

命题 `p7_stmt` 断言：对任意实数 $p$，被积函数
$e^{-x}/x^p$ 在 $(0,+\infty)$ 上可积（被积函数恒正，故等价于反常积分收敛）
当且仅当 $p<1$。其中 $x^p$ 用 `Real.rpow x p` 表示。
-/

/-- 第 7 题：反常积分 $\int_0^\infty e^{-x}/x^p\,dx$ 收敛当且仅当 $p<1$。 -/
abbrev p7_stmt : Prop :=
  ∀ p : ℝ,
    IntegrableOn (integrand7 p) (Set.Ioi (0 : ℝ)) ↔ p < 1

end

end awesome_exams.ma117.final.y2021_fall.p7
