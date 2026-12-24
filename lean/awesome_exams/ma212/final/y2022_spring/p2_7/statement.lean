module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import awesome_exams.ma212.final.y2022_spring.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-7

题面：设随机变量 $X_1,X_2,X_3$ 相互独立，且都服从参数为 $\lambda$ 的
泊松分布，令 $Y=\frac13(X_1+X_2+X_3)$，则 $Y^2$ 的数学期望等于
$\underline{\quad\quad\quad}$。

独立核算：设 $X_i\sim \mathrm{Poisson}(\lambda)$，则
$E(X_i)=\lambda$、$D(X_i)=\lambda$，故
$E(X_i^2)=D(X_i)+E(X_i)^2=\lambda+\lambda^2$。
令 $S=X_1+X_2+X_3$，由独立性
$E(S)=3\lambda$、$D(S)=3\lambda$，所以
$E(S^2)=D(S)+E(S)^2=3\lambda+9\lambda^2$。
又 $Y^2=S^2/9$，故
$$
E(Y^2)=\frac19(3\lambda+9\lambda^2)=\lambda^2+\frac{\lambda}{3}.
$$

答案：$\lambda^2+\dfrac{\lambda}{3}$。
-/

/-- 第 2-7 题：对于独立同分布 $\mathrm{Poisson}(\lambda)$ 的 $X_1,X_2,X_3$，
令 $Y=(X_1+X_2+X_3)/3$，则 $E(Y^2)=\lambda^2+\lambda/3$。 -/
abbrev p2_7_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℝ≥0) (X : Fin 3 → Ω → ℝ),
    (∀ i : Fin 3, HasLaw (X i) (Po(ℝ, r)) P) →
    iIndepFun X P →
    (∫ ω, (avg3 X ω) ^ 2 ∂P) = (r : ℝ) ^ 2 + (r : ℝ) / 3

end

end awesome_exams.ma212.final.y2022_spring.p2_7
