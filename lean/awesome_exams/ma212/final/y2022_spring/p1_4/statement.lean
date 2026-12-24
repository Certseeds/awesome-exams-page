module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import awesome_exams.ma212.final.y2022_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_4

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-4

题面：从总体 $X\sim N(\mu,\sigma^2)$ 中抽取简单随机样本 $X_1,X_2,X_3$，统计量
$$
\begin{array}{ll}
\hat\mu_1=\frac12 x_1+\frac13 x_2+\frac16 x_3, &
\hat\mu_2=\frac12 x_1+\frac14 x_2+\frac14 x_3,\\
\hat\mu_3=\frac13 x_1+\frac13 x_2+\frac13 x_3, &
\hat\mu_4=\frac15 x_1+\frac25 x_2+\frac25 x_3
\end{array}
$$
都是总体均值 $E X=\mu$ 的无偏估计量，则有效的估计量是( )
- (A) $\hat\mu_1$；
- (B) $\hat\mu_2$；
- (C) $\hat\mu_3$；
- (D) $\hat\mu_4$。

独立核算：
由于 $X_1,X_2,X_3$ 独立同分布于 $N(\mu,\sigma^2)$，
$\operatorname{Var}(\sum_i w_i X_i)=(\sum_i w_i^2)\sigma^2$。
各权重平方和分别为
$$
\sum_i w_{1,i}^2=\frac14+\frac19+\frac1{36}=\frac7{18},\quad
\sum_i w_{2,i}^2=\frac14+\frac1{16}+\frac1{16}=\frac38,
$$
$$
\sum_i w_{3,i}^2=3\cdot\frac19=\frac13,\quad
\sum_i w_{4,i}^2=\frac1{25}+\frac4{25}+\frac4{25}=\frac9{25}.
$$
比较得 $\frac13<\frac9{25}<\frac38<\frac7{18}$，故
$\hat\mu_3$ 的方差最小，是最有效的估计量，对应选项 (C)。
-/

/-- 1-4 题：四个线性估计量的方差依次为
$\frac7{18}\sigma^2,\frac38\sigma^2,\frac13\sigma^2,\frac9{25}\sigma^2$，
且 $\hat\mu_3$ 的方差严格小于其余三者（选项 C）。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ℝ) (s : ℝ≥0) (X : Fin 3 → Ω → ℝ),
    (∀ i : Fin 3, HasLaw (X i) (gaussianReal μ s) P) →
    iIndepFun X P →
    0 < (s : ℝ) →
    Var[estimator weight1 X; P] = (7 / 18 : ℝ) * (s : ℝ) ∧
    Var[estimator weight2 X; P] = (3 / 8 : ℝ) * (s : ℝ) ∧
    Var[estimator weight3 X; P] = (1 / 3 : ℝ) * (s : ℝ) ∧
    Var[estimator weight4 X; P] = (9 / 25 : ℝ) * (s : ℝ) ∧
    Var[estimator weight3 X; P] < Var[estimator weight1 X; P] ∧
    Var[estimator weight3 X; P] < Var[estimator weight2 X; P] ∧
    Var[estimator weight3 X; P] < Var[estimator weight4 X; P]

end

end awesome_exams.ma212.final.y2022_spring.p1_4
