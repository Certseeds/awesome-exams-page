module

public import awesome_exams.ma212.final.y2023_spring.p2_9.defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_9

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-9

原题面：设 $X_1,X_2,\cdots,X_n$ 为正态总体 $N(\mu,\sigma^2)$ 的一个样本，
则 $n(\bar X-\mu)^2+(n-1)S^2$ 的方差为 $\underline{\quad\quad\quad}$。

独立计算：由正态样本性质，
$$\frac{\sqrt n(\bar X-\mu)}{\sigma}=U\sim N(0,1),\qquad
\frac{(n-1)S^2}{\sigma^2}=V\sim\chi^2_{n-1},$$
且 $U,V$ 相互独立。于是
$$n(\bar X-\mu)^2+(n-1)S^2=\sigma^2(U^2+V).$$
对标准正态 $U$ 有 $E(U^2)=1$、$E(U^4)=3$，故
$\operatorname{Var}(U^2)=3-1=2$；对 $\chi^2_{n-1}$ 有
$\operatorname{Var}(V)=2(n-1)$。由独立性，
$$\operatorname{Var}(n(\bar X-\mu)^2+(n-1)S^2)
=\sigma^4\bigl(\operatorname{Var}(U^2)+\operatorname{Var}(V)\bigr)
=\sigma^4(2+2(n-1))=2n\sigma^4.$$
答案：$2n\sigma^4$。
-/

/-- 2-9 题：正态样本下 $n(\bar X-\mu)^2+(n-1)S^2$ 的方差为 $2n\sigma^4$。 -/
abbrev p2_9_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ σ : ℝ) (_hσ : 0 < σ) (X : Fin n → Ω → ℝ),
      (∀ i : Fin n,
        HasLaw (X i) (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) →
      iIndepFun X P →
      variance (fun ω : Ω => stat29 μ (fun i : Fin n => X i ω)) P =
        2 * (n : ℝ) * σ ^ 4

end

end awesome_exams.ma212.final.y2023_spring.p2_9
