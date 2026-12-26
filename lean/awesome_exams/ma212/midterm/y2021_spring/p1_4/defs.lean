module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-4 的给定对象

原题面：设随机变量 $X,Y$ 独立同分布，$X$ 的分布函数为 $F(x)$，则
$Z=\max(X,Y)$ 的分布函数为（ ）
(A) $F^2(z)$；(B) $1-F^2(z)$；(C) $(1-F(z))^2$；(D) $1-(1-F(z))^2$。

独立核算与答案：由 $X,Y$ 独立同分布，
$$F_Z(z)=P(\max(X,Y)\le z)=P(X\le z,\ Y\le z)
=P(X\le z)P(Y\le z)=F(z)^2,$$
故正确选项为 (A)。

建模约定：以任意概率测度 $\mu$ 表示 $X$（亦即 $Y$）的公共分布，
乘积测度 $\mu\otimes\mu$ 表示 $(X,Y)$ 的联合分布（即独立同分布），
`maxLaw14 μ` 是 $\max$ 的推前分布。
-/

/-- 独立同分布 $(X,Y)$ 的联合分布测度 $\mu\otimes\mu$。 -/
noncomputable def idPair14 (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.prod μ

/-- $Z=\max(X,Y)$ 的分布测度。 -/
noncomputable def maxLaw14 (μ : Measure ℝ) : Measure ℝ :=
  (idPair14 μ).map (fun p : ℝ × ℝ => max p.1 p.2)

end

end awesome_exams.ma212.midterm.y2021_spring.p1_4
