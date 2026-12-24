module

import Mathlib.Tactic.TypeStar
public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-4 的给定对象

原题面：$X_1,X_2,\cdots,X_n$ 是正态分布 $N(0,\sigma^2)$ 的一个样本，若统计量
$k\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2$ 为 $\sigma^2$ 的无偏估计，则 $k$ 的值应该为（ ）。
(A) $\frac{1}{2n}$；
(B) $\frac{1}{2n-1}$；
(C) $\frac{1}{2n-2}$；
(D) $\frac{1}{n-1}$。

独立核算：相邻差 $X_{i+1}-X_i$ 的方差为
$\mathrm{Var}(X_{i+1})+\mathrm{Var}(X_i)-2\mathrm{Cov}(X_{i+1},X_i)
=\sigma^2+\sigma^2-0=2\sigma^2$，均值 $0$，故
$E[(X_{i+1}-X_i)^2]=2\sigma^2$。共有 $n-1$ 项，因此
$$E\Big[k\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2\Big]=k\cdot 2(n-1)\sigma^2,$$
令其等于 $\sigma^2$ 得 $k=\frac{1}{2n-2}$，正确选项为 (C)。
-/

/-- 正态总体方差 $\sigma^2$ 对应的非负实数参数（供 `gaussianReal` 使用）。 -/
noncomputable def normalVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- 第 1-4 题中的相邻差分平方和
$\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2$（索引从 $0$ 开始编号，等价于
$\sum_{i=0}^{n-2}(X_{i+1}-X_i)^2$）。 -/
noncomputable def diffSum (n : ℕ) {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n - 1), (X (i + 1) ω - X i ω) ^ 2

end

end awesome_exams.ma212.final.y2021_fall.p1_4
