module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-4 的给定概念

题面：设随机变量 $X_1,X_2$ 的分布函数分别为 $F_1,F_2$，为使
$F(x)=aF_1(x)-bF_2(x)$ 成为某个随机变量的分布函数，哪个选项可行？
(A) $a=3/5,\ b=-2/5$；(B) $a=2/3,\ b=2/3$；
(C) $a=-1/2,\ b=3/2$；(D) $a=1/2,\ b=3/2$。

答案：(A)。此时 $F=\frac35F_1+\frac25F_2$ 是两个分布函数的凸组合，
仍为分布函数（对应概率测度 $\frac35\mu_1+\frac25\mu_2$）。
其余选项的极限 $F(+\infty)=a-b$ 分别为 $0,-2,-1$，均不为 $1$，
故不可能是分布函数。
-/

/-- $F:\mathbb R\to\mathbb R$ 是某个概率分布的分布函数：
存在概率测度 $\mu$ 使 $F(x)=\mu((-\infty,x])$。 -/
def IsCDF14 (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x : ℝ, F x = μ.real (Set.Iic x)

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_4
