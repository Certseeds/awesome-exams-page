module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-5 的给定概念

原题面：设随机变量 $X$ 的分布函数为 $F(x)$，且 $F(a)=0.5$，则正确的是（ ）
(A) 存在 $x_0<a$ 使 $F(x_0)>0.5$；
(B) 存在 $x_0$ 使 $F(x_0)>1$；
(C) 对任意 $x>a$ 有 $F(x)=1$；
(D) 对任意 $x>a$ 有 $F(x)\ge0.5$。

独立核算与答案：分布函数单调不减，且取值不超过 $1$。由单调性，
$a<x$ 蕴含 $F(a)\le F(x)$，即 $0.5\le F(x)$，故 (D) 正确。
(A) 与单调性矛盾；(B) 与分布函数值域 $[0,1]$ 矛盾；
(C) 过强，例如连续严格增的分布函数在 $x>a$ 处未必等于 $1$。

建模约定：`IsCDF15 F` 表示 $F$ 是某个概率测度的分布函数
$F(x)=\mu((-\infty,x])$。
-/

/-- $F:\mathbb R\to\mathbb R$ 是某个概率分布的分布函数。 -/
def IsCDF15 (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x : ℝ, F x = μ.real (Set.Iic x)

end

end awesome_exams.ma212.midterm.y2021_spring.p1_5
