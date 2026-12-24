module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-3 的给定对象

原题面：若
$$f(x)=\begin{cases}Ax^2,&1\le x\le 2,\\ Ax,&2<x<3,\\ 0,&\text{其它}\end{cases}$$
为某随机变量的密度函数，则常数 $A=$ ______。

独立核算：密度归一化要求
$$\int_1^2 Ax^2\,dx+\int_2^3 Ax\,dx
=A\cdot\frac{7}{3}+A\cdot\frac{5}{2}
=A\cdot\frac{29}{6}=1,$$
故 $A=\frac{6}{29}$。
-/

/-- 第 2-3 题中的分段函数 $f_A$。 -/
noncomputable def density23 (A x : ℝ) : ℝ :=
  if 1 ≤ x ∧ x ≤ 2 then A * x ^ 2
  else if 2 < x ∧ x < 3 then A * x
  else 0

/-- 由 $f_A$ 作为密度生成的测度
$\mu_A = \operatorname{volume.withDensity}(\operatorname{ofReal}\circ f_A)$。 -/
noncomputable def density23Measure (A : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density23 A x))

end

end awesome_exams.ma212.final.y2021_fall.p2_3
