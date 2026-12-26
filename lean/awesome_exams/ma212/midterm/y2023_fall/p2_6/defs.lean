module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-6 的给定对象

原题面：设随机变量 $X$ 的分布函数为
$F(x)=\frac{a e^{b x}}{1+2e^x}$，则 $a=\underline{\quad\quad\quad}$，
$b=\underline{\quad\quad\quad}$。

独立核算与答案：设 $F$ 为某概率测度的分布函数。当 $x\to+\infty$ 时
分母 $\sim2e^x$，分子为 $a e^{b x}$，故
$F(x)\sim\frac a2 e^{(b-1)x}$。若 $b>1$ 且 $a>0$，则 $F(x)\to+\infty$；
若 $a<0$ 则 $F(x)\to-\infty$；若 $a=0$ 则 $F\equiv0$；
若 $b<1$ 则 $F(x)\to0$；均不可能有极限 $1$。故必须 $b=1$，此时
$F(x)\to a/2$，从而 $a/2=1$，即 $a=2$。反之
$F(x)=\frac{2e^x}{1+2e^x}$ 单调连续地从 $0$ 增至 $1$，确为分布函数。
所以 $a=2,\ b=1$。

建模说明：`F26 a b x` 为 $a e^{b x}/(1+2e^x)$，`IsCDF26` 表示该函数
是某个概率测度的分布函数。命题断言 $F26\,2\,1$ 是分布函数，且
若 $F26\,a\,b$ 是分布函数则 $a=2,\ b=1$。
-/

/-- 待定参数函数 $F_{a,b}(x)=\dfrac{a e^{b x}}{1+2e^x}$。 -/
noncomputable def F26 (a b x : ℝ) : ℝ :=
  a * Real.exp (b * x) / (1 + 2 * Real.exp x)

/-- 函数 $F:\mathbb R\to\mathbb R$ 是某个概率测度的分布函数。 -/
def IsCDF26 (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x : ℝ, F x = μ.real (Set.Iic x)

end

end awesome_exams.ma212.midterm.y2023_fall.p2_6
