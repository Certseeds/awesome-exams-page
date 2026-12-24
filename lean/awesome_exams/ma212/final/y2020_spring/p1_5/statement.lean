module

public import awesome_exams.ma212.final.y2020_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_5

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-!
# MA212 2020 春 期末 选择题 1-5

原题面：设 $X_1,X_2,\cdots,X_n\ (n\ge 2)$ 是正态分布 $N(\mu,\sigma^2)$ 的一个样本，
若统计量
$K\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2$
为 $\sigma^2$ 的无偏估计，则 $K$ 的值应为( )。
- (A) $\frac{1}{2n}$；
- (B) $\frac{1}{2n-1}$；
- (C) $\frac{1}{2n-2}$；
- (D) $\frac{1}{n-1}$。

独立核算：
由于 $X_i$ 独立同分布于 $N(\mu,\sigma^2)$，对每个 $i$，
$$
E\bigl[(X_{i+1}-X_i)^2\bigr]
=\operatorname{Var}(X_{i+1}-X_i)
=\operatorname{Var}(X_{i+1})+\operatorname{Var}(X_i)
=2\sigma^2.
$$
故
$$
E\left[\sum_{i=1}^{n-1}(X_{i+1}-X_i)^2\right]
=2(n-1)\sigma^2.
$$
无偏性要求 $K\cdot 2(n-1)\sigma^2=\sigma^2$，即
$K=\dfrac{1}{2(n-1)}=\dfrac{1}{2n-2}$，对应选项 (C)。

形式化口径：以 $m$ 表示相邻差个数（即样本容量 $n=m+1$，$m\ge 1$），
则无偏性方程等价于 $K=\frac{1}{2m}$，即 $K=\frac{1}{2n-2}$。

答案：(C) $\frac{1}{2n-2}$。
-/

/-- 第 1-5 题：样本容量为 $m+1$（$m\ge 1$）时，统计量
$K\sum_{i=0}^{m-1}(X_{i+1}-X_i)^2$ 为 $\sigma^2$ 的无偏估计
当且仅当 $K=\frac{1}{2m}$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (mean : ℝ) (v : ℝ≥0), v ≠ 0 → ∀ K : ℝ,
    let P : Measure (Fin (m + 1) → ℝ) := productGaussian15 (m + 1) mean v
    (K * (∫ x : Fin (m + 1) → ℝ, diffSquares15 m x ∂P) = (v : ℝ)) ↔
      K = 1 / (2 * (m : ℝ))

end

end awesome_exams.ma212.final.y2020_spring.p1_5
