module

public import awesome_exams.ma212.final.y2019_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p1_3

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2019 春 期末 选择题 1-3

原题面：设 $X_1,X_2,\cdots,X_n$ 是来自总体 $X\sim N(\mu,\sigma^2)$
的独立样本，$\bar X$ 是样本均值，则
(A) $E(\bar X)=0,\ D(\bar X)=1$；
(B) $E(\bar X)=0,\ D(\bar X)=\sigma^2$；
(C) $E(\bar X)=\mu,\ D(\bar X)=\frac{\sigma^2}{n}$；
(D) $E(\bar X)=\mu,\ D(\bar X)=\sigma^2$。

独立计算与答案：**（C）**。

由独立同分布及 $E(X_i)=\mu$、$D(X_i)=\sigma^2$：
$$E(\bar X)=\frac1n\sum_{i=1}^n E(X_i)=\mu,$$
$$D(\bar X)=\frac1{n^2}\sum_{i=1}^n D(X_i)
 =\frac1{n^2}\cdot n\sigma^2=\frac{\sigma^2}{n}.$$
故正确选项为 (C)。

形式化命题 `p1_3_stmt`：对任意 $n\ge1$、$\mu\in\mathbb R$ 及方差参数
`v : ℝ≥0`（即 $\sigma^2=v$），在样本联合分布 `sampleLaw n μ v` 下，
样本均值 `sampleMean n` 的期望为 `μ`、方差为 `(v : ℝ) / n`。
-/

/-- 第 1-3 题：$E(\bar X)=\mu$，$D(\bar X)=\sigma^2/n$（对应选项 (C)）。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : ℝ) (v : ℝ≥0),
    (∫ ω, sampleMean n ω ∂(sampleLaw n μ v) = μ) ∧
    (ProbabilityTheory.variance (sampleMean n) (sampleLaw n μ v) =
      (v : ℝ) / (n : ℝ))

end

end awesome_exams.ma212.final.y2019_spring.p1_3
