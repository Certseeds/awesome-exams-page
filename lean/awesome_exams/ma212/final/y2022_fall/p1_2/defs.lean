module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-2 的给定概念

原题面：假设 $Z\sim N(0,1)$。则 $E(1+Z+Z^2+Z^3)$ 的值为（ ）。
选项：A. 0，B. 1，C. 2，D. 3。

独立计算：由标准正态分布的对称性，$E(Z)=0$、$E(Z^3)=0$，
而 $E(Z^2)=\operatorname{Var}(Z)=1$，故
$$E(1+Z+Z^2+Z^3)=1+0+1+0=2,$$
正确选项为 **C**。

形式化约定：标准正态分布取 Mathlib 的 `ProbabilityTheory.gaussianReal 0 1`；
期望写成对概率测度的 Bochner 积分。
-/

/-- 标准正态分布 $N(0,1)$。 -/
noncomputable def standardNormal : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

end

end awesome_exams.ma212.final.y2022_fall.p1_2
