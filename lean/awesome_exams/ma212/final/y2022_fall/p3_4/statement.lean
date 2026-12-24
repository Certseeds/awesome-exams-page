module

public import awesome_exams.ma212.final.y2022_fall.p3_4.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-4

原题面：已知总体 $X$ 的密度函数为
$$f(x)=\begin{cases}\sqrt\theta\,x^{\sqrt\theta-1},&0\le x\le1,\ \theta>0,\\
0,&\text{otherwise,}\end{cases}$$
其中 $\theta$ 为未知参数。设 $X_1,X_2,\cdots,X_n$ 为总体的一个样本，
$x_1,x_2,\cdots,x_n$ 为相应的样本值。
(1) 求未知参数 $\theta$ 的矩估计量和矩估计值；
(2) 求未知参数 $\theta$ 的最大似然估计值。

独立计算与答案：
- (1) $E_\theta[X]=\dfrac{\sqrt\theta}{\sqrt\theta+1}$；令样本均值
  $m=\bar x$ 等于它，解得
  $$\hat\theta=\left(\frac{\bar X}{1-\bar X}\right)^2,\qquad
  \hat\theta_{\text{值}}=\left(\frac{\bar x}{1-\bar x}\right)^2.$$
- (2) 当 $0<x_i<1$ 时，对数似然
  $\ell(\theta)=\frac n2\log\theta+(\sqrt\theta-1)\sum_i\log x_i$
  的驻点满足 $\sqrt\theta=-n/\sum_i\log x_i$，为最大值点，故最大似然估计值为
  $$\hat\theta_{\mathrm{MLE}}
  =\frac{n^2}{\left(\sum_{i=1}^n\log x_i\right)^2}.$$

形式化约定：
- 3-4(1) 断言总体一阶矩公式，且矩方程 $\bar x=E_\theta[X]$ 的解唯一为
  $\theta=(\bar x/(1-\bar x))^2$；
- 3-4(2) 断言对任意容量 $n\ge1$ 且各样本值在 $(0,1)$ 内，
  $\theta=n^2/(\sum_i\log x_i)^2$ 满足 `IsMLE34`。
-/

/-- 3-4(1)：总体一阶矩及解矩方程所得的矩估计。 -/
abbrev p3_4_1_stmt : Prop :=
  (∀ θ : ℝ, 0 < θ →
      ∫ x : ℝ, x ∂(popMeasure34 θ) =
        Real.sqrt θ / (Real.sqrt θ + 1)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (xs : Fin n → ℝ),
      (∀ i, 0 < xs i ∧ xs i < 1) → ∀ θ : ℝ, 0 < θ →
        (sampleMean n xs = ∫ x : ℝ, x ∂(popMeasure34 θ) ↔
          θ = (sampleMean n xs / (1 - sampleMean n xs)) ^ 2))

/-- 3-4(2)：最大似然估计值为
$\frac{n^2}{(\sum_i\log x_i)^2}$。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (xs : Fin n → ℝ),
    (∀ i, 0 < xs i ∧ xs i < 1) →
    IsMLE34 n xs ((n : ℝ) ^ 2 / (∑ i : Fin n, Real.log (xs i)) ^ 2)

/-- 第 3-4 题两个小问的合取。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.final.y2022_fall.p3_4
