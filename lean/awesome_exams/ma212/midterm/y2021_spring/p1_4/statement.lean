module

public import awesome_exams.ma212.midterm.y2021_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-4

原题面：设随机变量 $X,Y$ 独立同分布，$X$ 的分布函数为 $F(x)$，则
$Z=\max(X,Y)$ 的分布函数为（ ）
(A) $F^2(z)$；(B) $1-F^2(z)$；(C) $(1-F(z))^2$；(D) $1-(1-F(z))^2$。

独立核算与答案：$Z\le z$ 等价于 $X\le z$ 且 $Y\le z$，由独立性
$$F_Z(z)=P(X\le z,\ Y\le z)=P(X\le z)P(Y\le z)=F(z)^2,$$
故正确选项为 (A)。
-/

/-- 选择题 1-4（选项 (A)）：独立同分布 $X,Y$（公共分布 $\mu$）时，
$Z=\max(X,Y)$ 的分布函数满足 $F_Z(z)=F(z)^2$。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ),
    (maxLaw14 μ).real (Set.Iic z) = (μ.real (Set.Iic z)) ^ 2

end

end awesome_exams.ma212.midterm.y2021_spring.p1_4
