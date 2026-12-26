module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-4 的给定概念

原题面：设 $F_1(x),F_2(x)$ 是一维分布函数，常数 $a,b>0$。
若 $aF_1(x)+bF_2(x)$ 也是分布函数，则常数 $a,b$ 满足的条件为
$\underline{\quad\quad\quad}$。

独立核算与答案：对任意一维分布函数 $F$，有
$\lim_{x\to+\infty}F(x)=1$。若 $G(x)=aF_1(x)+bF_2(x)$ 是分布函数，
则一方面 $G(x)\to a+b$（$x\to+\infty$），另一方面
$G(x)\to1$，故 $a+b=1$。反之，当 $a,b\ge0$ 且 $a+b=1$ 时，
$aF_1+bF_2$ 是分布函数的凸组合，仍为分布函数，故条件为 $a+b=1$。

建模约定：原题英文 "one dimensional distribution" 省略了 "function"，
按一维分布函数理解（$a,b>0$ 为原题附加的符号条件）。`IsCDF24 F` 表示
存在概率测度 $\mu$ 使 $F(x)=\mu((-\infty,x])$。
-/

/-- $F:\mathbb R\to\mathbb R$ 是某个概率分布的分布函数。 -/
def IsCDF24 (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x : ℝ, F x = μ.real (Set.Iic x)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_4
