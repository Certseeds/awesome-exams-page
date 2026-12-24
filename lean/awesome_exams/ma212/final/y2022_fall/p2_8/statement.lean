module

public import awesome_exams.ma212.final.y2022_fall.p2_8.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_8

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-8

原题面：设 $X_1,X_2,\cdots,X_n$ 为二项分布总体 $X\sim b(6,p)$ 的一个样本，
若 $\bar X-kS^2$ 为参数 $6p^2$ 的一个无偏估计，则
$k=\underline{\quad\quad\quad}$。

独立计算与答案：$E[\bar X]=6p$，$E[S^2]=6p(1-p)$，所以
$E[\bar X-kS^2]=6p-6kp(1-p)=6p^2$ 当且仅当 $k=1$（当 $0<p<1$）。
答案为 $k=1$。

形式化约定：命题断言对任意样本容量 $n\ge2$ 与 $p\in(0,1)$，
估计量 $\bar X-kS^2$ 关于参数 $6p^2$ 无偏当且仅当 $k=1$。
-/

/-- 填空题 2-8：$\bar X-kS^2$ 为 $6p^2$ 的无偏估计当且仅当 $k=1$。 -/
abbrev p2_8_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : BinomialParam),
    0 < p.val → p.val < 1 → ∀ k : ℝ,
    (∫ X : Fin n → ℝ,
        (sampleMean n X - k * sampleVariance n X)
          ∂(binomialSampleMeasure n p) = 6 * p.val ^ 2) ↔ k = 1

end

end awesome_exams.ma212.final.y2022_fall.p2_8
