module

public import awesome_exams.ma212.final.y2021_fall.p1_5.defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-5

原题面：$X_1,X_2,\cdots,X_n$ 来自正态总体 $N(0,\sigma^2)$ 的样本，现检验假设
$H_0:\sigma^2=1$；$H_1:\sigma^2\neq 1$，则选用统计量（ ）。
(A) $\frac{\bar x}{s}\sqrt n$；
(B) $(n-1)S^2$；
(C) $\sum_{i=1}^n X_i^2$；
(D) $\sqrt n\bar X$。

独立核算与答案：原假设 $H_0:\sigma^2=1$ 下 $X_i$ 独立同分布于 $N(0,1)$，
故平方和 $\sum_{i=1}^n X_i^2$ 服从自由度为 $n$ 的 $\chi^2$ 分布
（即 $\Gamma(n/2,1/2)$ 分布），其分布完全已知、不含未知参数，因此选用
统计量 $\sum_{i=1}^n X_i^2$，正确选项为 (C)。

命题 `p1_5_stmt` 断言：在 $H_0$ 下，对任意 $n\ge 1$ 及独立同分布的
$N(0,1)$ 样本，平方和 $\sum_{i=1}^n X_i^2$ 的分布为 $\chi^2(n)$。
-/

/-- 1-5 题（选项 (C)）：在 $H_0:\sigma^2=1$ 下，
$\sum_{i=1}^n X_i^2\sim\chi^2(n)$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ),
    iIndepFun X P →
    (∀ i : Fin n, HasLaw (X i) (gaussianReal 0 1) P) →
    HasLaw (fun ω => ∑ i : Fin n, (X i ω) ^ 2)
      (chiSquareMeasure n) P

end

end awesome_exams.ma212.final.y2021_fall.p1_5
