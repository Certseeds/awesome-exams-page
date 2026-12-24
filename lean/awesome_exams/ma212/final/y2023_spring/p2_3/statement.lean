module

public import awesome_exams.ma212.final.y2023_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-3

原题面：设随机变量 $X$ 服从参数为 $\lambda$ 的泊松分布，若
$E[(X-1)(X+3)]=1$，则 $\lambda=\underline{\quad\quad\quad}$。

独立计算：对 $X\sim\mathrm{Poisson}(\lambda)$ 有
$E(X)=\lambda$，$E(X^2)=\operatorname{Var}(X)+(E X)^2=\lambda+\lambda^2$。
展开 $(X-1)(X+3)=X^2+2X-3$，故
$$E[(X-1)(X+3)]=(\lambda+\lambda^2)+2\lambda-3=\lambda^2+3\lambda-3.$$
令其等于 $1$：$\lambda^2+3\lambda-4=(\lambda-1)(\lambda+4)=0$。
由于泊松参数 $\lambda\ge0$，唯一解为 $\lambda=1$。
答案：$1$。
-/

/-- 2-3 题：泊松参数 $\lambda\ge0$ 满足 $E[(X-1)(X+3)]=1$ 当且仅当 $\lambda=1$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ lam : ℝ≥0, poissonMoment23 lam = 1 ↔ lam = 1

end

end awesome_exams.ma212.final.y2023_spring.p2_3
