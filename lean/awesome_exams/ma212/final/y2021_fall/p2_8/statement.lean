module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_8

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-8

原题面：设随机变量 $X$ 的数学期望 $E(X)=\mu$，方差 $D(X)=\sigma^2$，则由
切比雪夫不等式，有 $P(|X-\mu|\ge 3\sigma)\le$ ______。

独立核算与答案：由切比雪夫不等式
$$P(|X-\mu|\ge c)\le\frac{D(X)}{c^2},$$
取 $c=3\sigma$（$\sigma>0$）得
$$P(|X-\mu|\ge 3\sigma)\le\frac{\sigma^2}{9\sigma^2}=\frac19.$$
-/

/-- 2-8 题：由切比雪夫不等式，$P(|X-\mu|\ge3\sigma)\le\frac19$。 -/
abbrev p2_8_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (μ σ : ℝ),
    MemLp X 2 P → 0 < σ →
    (∫ ω, X ω ∂P = μ) →
    (ProbabilityTheory.variance X P = σ ^ 2) →
    P.real {ω : Ω | 3 * σ ≤ |X ω - μ|} ≤ (1 : ℝ) / 9

end

end awesome_exams.ma212.final.y2021_fall.p2_8
