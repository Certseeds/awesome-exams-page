module

public import awesome_exams.ma212.final.y2021_fall.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-3

原题面：已知随机变量 $X$ 和 $Y$ 分别服从正态分布 $N(1,9)$ 和 $N(0,16)$，
且 $X$ 和 $Y$ 形成二维正态分布，它的相关系数
$\rho_{XY}=-\frac12$。设 $Z=\frac X3+\frac Y2$。
a) 求 $Z$ 的数学期望 $E(Z)$ 和方差 $D(Z)$。
b) 求 $X$ 与 $Z$ 的相关系数 $\rho_{XZ}$；
c) 问 $X$ 与 $Z$ 是否相关？它们也相互独立吗？为什么？

独立核算与答案：
a) $E(Z)=\frac13$，$D(Z)=3$；
b) $\rho_{XZ}=0$；
c) $X$ 与 $Z$ 不相关（$\rho_{XZ}=0$），且因二维正态的线性变换仍为二维正态，
   零协方差推出独立，故 $X$ 与 $Z$ 相互独立。
-/

/-- 3-3(a) 题：$E(Z)=\frac13$，$D(Z)=3$。 -/
abbrev p3_3_1_stmt : Prop :=
  (∫ z, Z33 z ∂bivar33 = (1 : ℝ) / 3) ∧
  ProbabilityTheory.variance Z33 bivar33 = (3 : ℝ)

/-- 3-3(b) 题：$X$ 与 $Z$ 的相关系数为 $0$。 -/
abbrev p3_3_2_stmt : Prop :=
  corr33 X33 Z33 = 0

/-- 3-3(c) 题：$X$ 与 $Z$ 不相关且相互独立。 -/
abbrev p3_3_3_stmt : Prop :=
  corr33 X33 Z33 = 0 ∧ IndepFun X33 Z33 bivar33

/-- 第 3-3 题：(a)、(b)、(c) 三问的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt ∧ p3_3_3_stmt

end

end awesome_exams.ma212.final.y2021_fall.p3_3
