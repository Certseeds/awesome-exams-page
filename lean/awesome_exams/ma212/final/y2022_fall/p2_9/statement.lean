module

public import awesome_exams.ma212.final.y2022_fall.p2_9.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_9

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-9

原题面：设 $X_1,X_2,\cdots,X_n$ 为正态总体 $N(\mu,\sigma^2)$ 的一个样本，
则
$$\frac{n(\bar X-\mu)^2}{\sigma^2}+\frac{(n-1)S^2}{\sigma^2}$$
服从分布 $\underline{\quad\quad\quad}$。

独立计算与答案：令 $Z_i=(X_i-\mu)/\sigma\sim N(0,1)$ 独立，则
$$\frac{n(\bar X-\mu)^2}{\sigma^2}+\frac{(n-1)S^2}{\sigma^2}
=\frac1n\Bigl(\sum_i Z_i\Bigr)^2+\sum_i(Z_i-\bar Z)^2
=\sum_i Z_i^2\sim\chi^2(n).$$
答案为 $\chi^2(n)$（自由度为 $n$ 的卡方分布）。

形式化约定：命题断言对任意 $n\ge2$、$\mu\in\mathbb R$、$\sigma>0$，
`stat29 n μ σ` 在独立正态样本联合分布下的推前分布为 `chiSquare n`。
-/

/-- 填空题 2-9：该统计量服从 $\chi^2(n)$ 分布。 -/
abbrev p2_9_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (μ σ : ℝ), 0 < σ →
    (normalSampleMeasure n μ σ).map (stat29 n μ σ) = chiSquare n

end

end awesome_exams.ma212.final.y2022_fall.p2_9
