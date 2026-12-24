module

public import awesome_exams.ma212.final.y2021_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-5

原题面：设 $X$ 服从参数为 $\lambda>0$ 的泊松分布，且已知
$E[(X-1)(X-2)]=1$，则 $\lambda=$ ______。

独立核算与答案：$E(X)=\lambda$，$E(X^2)=\lambda^2+\lambda$，所以
$E[(X-1)(X-2)]=\lambda^2-2\lambda+2=(\lambda-1)^2+1$。
令其等于 $1$ 得 $\lambda=1$。答案为 $1$。
-/

/-- 2-5 题：对 $\lambda>0$，若 $\mathbb E_\lambda[(X-1)(X-2)]=1$，
则 $\lambda=1$（且 $\lambda=1$ 时确实等于 $1$）。 -/
abbrev p2_5_stmt : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ((∫ x : ℝ, ((x - 1) * (x - 2)) ∂(poissonReal lam)) = 1 ↔ lam = 1)

end

end awesome_exams.ma212.final.y2021_fall.p2_5
