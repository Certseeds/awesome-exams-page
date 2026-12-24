module

public import awesome_exams.ma212.final.y2022_fall.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-2

原题面：设 $X_i\ (i=1,2,3)$ 是相互独立的泊松随机变量，均值分别为
$\lambda_i,\ i=1,2,3$。令 $X=X_1+X_2,\ Y=X_2+X_3$，称 $(X,Y)$ 为二元泊松随机变量。
(1) 求 $E[X]$ 和 $D[Y]$；
(2) 求 $\operatorname{Cov}(X,Y)$；
(3) 求 $(X,Y)$ 的联合频率函数 $P\{X=i,Y=j\}$。

独立计算与答案：
- (1) $E[X]=\lambda_1+\lambda_2$，$D[Y]=\lambda_2+\lambda_3$；
- (2) $\operatorname{Cov}(X,Y)=\lambda_2$；
- (3)
  $$P\{X=i,Y=j\}=e^{-(\lambda_1+\lambda_2+\lambda_3)}
  \sum_{k=0}^{\min(i,j)}
  \frac{\lambda_1^{i-k}\lambda_2^k\lambda_3^{j-k}}
       {(i-k)!\,k!\,(j-k)!}.$$

形式化约定：命题对任意参数 `l : Fin 3 → ℝ≥0` 成立；
(1) 断言期望与方差的等式；
(2) 断言协方差等于 `l 1`；
(3) 断言事件 $\{X_{\mathrm{nat}}=i,\ Y_{\mathrm{nat}}=j\}$ 的实概率等于上述求和。
-/

/-- 3-2(1)：$E[X]=\lambda_1+\lambda_2$ 且 $D[Y]=\lambda_2+\lambda_3$。 -/
abbrev p3_2_1_stmt : Prop :=
  ∀ l : Fin 3 → ℝ≥0,
    (∫ p : Fin 3 → ℕ, Xval p ∂(poissonTriple l) =
        (l 0 : ℝ) + (l 1 : ℝ)) ∧
      ProbabilityTheory.variance Yval (poissonTriple l) =
        (l 1 : ℝ) + (l 2 : ℝ)

/-- 3-2(2)：$\operatorname{Cov}(X,Y)=\lambda_2$。 -/
abbrev p3_2_2_stmt : Prop :=
  ∀ l : Fin 3 → ℝ≥0,
    ProbabilityTheory.covariance Xval Yval (poissonTriple l) = (l 1 : ℝ)

/-- 3-2(3)：$(X,Y)$ 的联合频率函数公式。 -/
abbrev p3_2_3_stmt : Prop :=
  ∀ (l : Fin 3 → ℝ≥0) (i j : ℕ),
    (poissonTriple l).real
        {p : Fin 3 → ℕ | Xnat p = i ∧ Ynat p = j} =
      ∑ k ∈ Finset.range (min i j + 1),
        poissonPmf (l 0) (i - k) * poissonPmf (l 1) k *
          poissonPmf (l 2) (j - k)

/-- 第 3-2 题三个小问的合取。 -/
abbrev p3_2_stmt : Prop :=
  p3_2_1_stmt ∧ p3_2_2_stmt ∧ p3_2_3_stmt

end

end awesome_exams.ma212.final.y2022_fall.p3_2
