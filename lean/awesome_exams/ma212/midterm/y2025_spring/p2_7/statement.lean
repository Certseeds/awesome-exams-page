module

public import awesome_exams.ma212.midterm.y2025_spring.p2_7.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-7

原题面：若 $X\sim N(\mu,4)$ 且 $P(X\le1)=0.1587$，求 $\mu$
（提示 $\Phi(1)=0.8413$）。

独立核算与答案：标准差为 $2$，故
$P(X\le1)=\Phi((1-\mu)/2)$。又 $\Phi(-1)=1-\Phi(1)$；
按提示值 $\Phi(1)=0.8413$、$P(X\le1)=0.1587=1-0.8413=\Phi(-1)$，
由 $\Phi$ 严格单调得 $(1-\mu)/2=-1$，故 $\mu=3$。

说明：$0.1587,0.8413$ 为四位小数近似；真实精确解约为 $\mu=2.99963$。
命题中把 $\Phi(1)=0.8413$ 作为显式前提，按题面近似值推理。
-/

/-- 填空题 2-7：标准化恒等式、对称性，以及由题面近似值推出 $\mu=3$。 -/
abbrev p2_7_stmt : Prop :=
  (∀ μ : ℝ, IsProbabilityMeasure (normal27 μ)) ∧
  (∀ μ : ℝ, (normal27 μ).real (Set.Iic (1 : ℝ)) =
    Phi27 ((1 - μ) / 2)) ∧
  Phi27 (-1) = 1 - Phi27 1 ∧
  (Phi27 1 = 8413 / 10000 →
    ∀ μ : ℝ,
      (normal27 μ).real (Set.Iic (1 : ℝ)) = 1587 / 10000 →
        μ = 3)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_7
