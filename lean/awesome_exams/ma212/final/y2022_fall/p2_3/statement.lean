module

public import awesome_exams.ma212.final.y2022_fall.p2_3.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-3

原题面：已知随机变量 $X$ 的密度函数为
$$f(x)=Ae^{-x^2+2x-1},\qquad -\infty<x<\infty,$$
其中 $A$ 为常数，则 $E[X^2]$ 的具体的值
$=\underline{\quad\quad\quad}$。

独立计算与答案：把指数配方得 $f(x)=Ae^{-(x-1)^2}$，它是
$N(1,1/2)$ 的密度乘以适当常数；归一化给出 $A=1/\sqrt{\pi}$，
从而 $X\sim N(1,1/2)$，故 $E[X^2]=\frac12+1^2=\dfrac32$。

形式化约定：命题断言若 `densityMeasure23 A` 是概率测度（总质量为 $1$），
则其二次矩为 $3/2$。
-/

/-- 填空题 2-3：在 $f(x)=Ae^{-x^2+2x-1}$ 为概率密度的条件下，
$E[X^2]=3/2$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ A : ℝ, densityMeasure23 A Set.univ = 1 →
    ∫ x : ℝ, x ^ 2 ∂(densityMeasure23 A) = 3 / 2

end

end awesome_exams.ma212.final.y2022_fall.p2_3
