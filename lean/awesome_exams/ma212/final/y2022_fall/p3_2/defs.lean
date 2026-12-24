module

public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_2

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-2 的给定概念

原题面：设 $X_i\ (i=1,2,3)$ 是相互独立的泊松随机变量，均值分别为
$\lambda_i,\ i=1,2,3$。令 $X=X_1+X_2,\ Y=X_2+X_3$，称 $(X,Y)$ 为二元泊松随机变量。
(1) 求 $E[X]$ 和 $D[Y]$；
(2) 求 $\operatorname{Cov}(X,Y)$；
(3) 求 $(X,Y)$ 的联合频率函数 $P\{X=i,Y=j\}$。

独立计算：由独立性与泊松分布的可加性，
- $E[X]=\lambda_1+\lambda_2$，$D[Y]=\lambda_2+\lambda_3$；
- $\operatorname{Cov}(X,Y)=\operatorname{Cov}(X_1+X_2,X_2+X_3)
  =D[X_2]=\lambda_2$；
- 当 $i,j\ge0$ 时，令 $k=X_2$，则 $0\le k\le\min(i,j)$，
  $X_1=i-k,\ X_3=j-k$，故
  $$P\{X=i,Y=j\}
  =e^{-(\lambda_1+\lambda_2+\lambda_3)}
    \sum_{k=0}^{\min(i,j)}
      \frac{\lambda_1^{i-k}}{(i-k)!}
      \frac{\lambda_2^k}{k!}
      \frac{\lambda_3^{j-k}}{(j-k)!}.$$

形式化约定：以 `Fin 3 → ℕ` 上三个独立泊松测度的乘积
`Measure.pi (fun i ↦ poissonMeasure (l i))` 作为联合分布空间；
`Xval`、`Yval` 为取实数值的和，`Xnat`、`Ynat` 为取自然数值的和；
联合频率函数用该乘积测度的 `Measure.real` 及显式 `poissonPmf` 表达。
-/

/-- 三个相互独立泊松随机变量的联合分布。 -/
noncomputable def poissonTriple (l : Fin 3 → ℝ≥0) : Measure (Fin 3 → ℕ) :=
  MeasureTheory.Measure.pi
    (fun i : Fin 3 => ProbabilityTheory.poissonMeasure (l i))

/-- 自然数值的 $X=X_1+X_2$。 -/
def Xnat (p : Fin 3 → ℕ) : ℕ := p 0 + p 1

/-- 自然数值的 $Y=X_2+X_3$。 -/
def Ynat (p : Fin 3 → ℕ) : ℕ := p 1 + p 2

/-- 实数值的 $X=X_1+X_2$。 -/
def Xval (p : Fin 3 → ℕ) : ℝ := (p 0 : ℝ) + (p 1 : ℝ)

/-- 实数值的 $Y=X_2+X_3$。 -/
def Yval (p : Fin 3 → ℕ) : ℝ := (p 1 : ℝ) + (p 2 : ℝ)

/-- 参数为 `r` 的泊松分布的概率质量函数
$e^{-r}r^n/n!$。 -/
noncomputable def poissonPmf (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

end

end awesome_exams.ma212.final.y2022_fall.p3_2
