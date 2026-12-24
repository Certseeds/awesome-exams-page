module

public import awesome_exams.ma212.final.y2021_fall.p3_4.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-4

原题面：设 $X_1,X_2,\cdots,X_n$ 为取自总体 $X$ 的样本，
$X_1,X_2,\cdots,X_n$ 为样本观察值，总体的概率密度函数为
$$f(x)=\begin{cases}\frac{\theta}{x^{\theta+1}},&x>1,\ \theta>1,\\0,&x\le1.\end{cases}$$
求参数 $\theta$ 的矩估计量和最大似然估计量。

独立核算与答案：
- 总体均值 $E(X)=\frac{\theta}{\theta-1}$，矩估计量
  $\hat\theta_{\mathrm{MM}}=\frac{\bar X}{\bar X-1}$；
- 对数似然 $\ell(\theta)=n\log\theta-(\theta+1)\sum_i\log x_i$，
  在 $\theta>1$ 上当 $n/\sum_i\log x_i>1$ 时其唯一最大点为
  $\hat\theta_{\mathrm{MLE}}=\frac{n}{\sum_{i=1}^n\log X_i}$
  （临界点方程 $n/\theta-\sum_i\log x_i=0$）。
-/

/-- 3-4 题：总体一阶矩公式、矩估计量公式与最大似然估计量公式。 -/
abbrev p3_4_stmt : Prop :=
  (∀ θ : ℝ, 1 < θ → popMean θ = θ / (θ - 1)) ∧
  (∀ (n : ℕ), 0 < n → ∀ x : Fin n → ℝ,
    (∀ i : Fin n, 1 < x i) →
    (let m := sampleMean x
     isMomentEstimator x (m / (m - 1)) ∧
       ∀ t : ℝ, isMomentEstimator x t → t = m / (m - 1))) ∧
  (∀ (n : ℕ), 0 < n → ∀ x : Fin n → ℝ,
    (∀ i : Fin n, 1 < x i) →
    (let S := ∑ i : Fin n, Real.log (x i)
     1 < (n : ℝ) / S →
     isMLE x ((n : ℝ) / S) ∧
       ∀ t : ℝ, isMLE x t → t = (n : ℝ) / S))

end

end awesome_exams.ma212.final.y2021_fall.p3_4
