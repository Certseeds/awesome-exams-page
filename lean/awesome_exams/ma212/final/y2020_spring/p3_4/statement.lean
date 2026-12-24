module

public import awesome_exams.ma212.final.y2020_spring.p3_4.defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_4

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 问答题 3-4

原题面：设随机变量 $X$ 的密度函数为
$f(x,\theta)=\begin{cases}\theta x^{\theta-1},&0<x<1,\\0,&\text{其它},\end{cases}$
其中 $\theta>0$ 为未知参数，$X_1,X_2,\cdots,X_n$ 是 $X$ 的简单随机样本
（样本观察值记为 $x_1,\dots,x_n$）。
(1) 求 $\theta$ 的最大似然估计量；
(2) 求 $\theta$ 的矩估计量。

独立核算：

(1) 对 $x_i\in(0,1)$，似然函数为
$$
L(\theta)=\prod_{i=1}^n \theta x_i^{\theta-1}
=\theta^n\left(\prod_{i=1}^n x_i\right)^{\theta-1}.
$$
对数似然为
$\ell(\theta)=n\ln\theta+(\theta-1)\sum_{i=1}^n\ln x_i$。
由 $\ell'(\theta)=\frac n\theta+\sum_{i=1}^n\ln x_i=0$ 得
$$
\hat\theta_{\mathrm{MLE}}=-\frac{n}{\sum_{i=1}^n\ln x_i}
$$
（因 $0<x_i<1$ 故 $\ln x_i<0$，从而该估计量 $>0$），
且 $\ell''(\theta)=-n/\theta^2<0$，故确为唯一极大值点。

(2) 总体一阶矩为
$$
E_\theta(X)=\int_0^1 x\cdot\theta x^{\theta-1}\,dx
=\theta\int_0^1 x^\theta\,dx
=\frac{\theta}{\theta+1}.
$$
令 $E_\theta(X)=\bar x$，解得 $\theta=\frac{\bar x}{1-\bar x}$，
即矩估计量为
$$
\hat\theta_{\mathrm{MM}}=\frac{\bar X}{1-\bar X}.
$$

形式化中，`likelihood34` 给出似然函数，`mle34` 给出最大似然估计量，
`mom34` 给出矩估计量；命题 (1) 断言 `mle34` 为正且为严格唯一极大值点，
命题 (2) 断言总体均值方程 $E_\theta(X)=\bar x$ 与 $\theta=\text{mom34}$ 等价。

答案：(1) $\hat\theta_{\mathrm{MLE}}=-\frac{n}{\sum_{i=1}^n\ln X_i}$；
(2) $\hat\theta_{\mathrm{MM}}=\frac{\bar X}{1-\bar X}$。
-/

/-- 第 3-4(1) 题：对 $(0,1)$ 中的样本观察值，`mle34` 是似然函数的唯一
最大似然估计量（且为正）。 -/
abbrev p3_4_1_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : Fin n → ℝ,
    (∀ i : Fin n, 0 < x i ∧ x i < 1) →
    (0 < mle34 n x) ∧
      (∀ θ : ℝ, 0 < θ → likelihood34 n x θ ≤ likelihood34 n x (mle34 n x)) ∧
      (∀ θ : ℝ, 0 < θ → likelihood34 n x θ = likelihood34 n x (mle34 n x) →
        θ = mle34 n x)

/-- 第 3-4(2) 题：对 $(0,1)$ 中的样本观察值，矩估计量 `mom34` 满足
总体均值方程 $E_\theta(X)=\bar x$，且该方程在 $\theta>0$ 中的解唯一地由
`mom34` 给出。 -/
abbrev p3_4_2_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : Fin n → ℝ,
    (∀ i : Fin n, 0 < x i ∧ x i < 1) →
    ∀ θ : ℝ, 0 < θ →
      IsProbabilityMeasure (measure34 θ) ∧
        ((∫ t : ℝ, t ∂(measure34 θ)) = sampleMean34 n x ↔
          θ = mom34 n x)

/-- 第 3-4 题总命题：两个小问结论的合取。 -/
abbrev p3_4_stmt : Prop :=
  p3_4_1_stmt ∧ p3_4_2_stmt

end

end awesome_exams.ma212.final.y2020_spring.p3_4
