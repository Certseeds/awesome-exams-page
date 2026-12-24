module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-5 的给定对象

原题面：设 $X$ 服从参数为 $\lambda>0$ 的泊松分布，且已知
$E[(X-1)(X-2)]=1$，则 $\lambda=$ ______。

独立核算：泊松分布 $E(X)=\lambda$，$E(X^2)=\lambda^2+\lambda$，故
$$E[(X-1)(X-2)]=E(X^2)-3E(X)+2
=\lambda^2+\lambda-3\lambda+2=(\lambda-1)^2+1.$$
由 $E[(X-1)(X-2)]=1$ 得 $(\lambda-1)^2=0$，即 $\lambda=1$
（满足 $\lambda>0$）。
-/

/-- 参数为实数 $\lambda$ 的泊松分布（作为 $\mathbb R$ 上的测度）。 -/
noncomputable def poissonReal (lam : ℝ) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure (Real.toNNReal lam)).map (Nat.cast : ℕ → ℝ)

end

end awesome_exams.ma212.final.y2021_fall.p2_5
