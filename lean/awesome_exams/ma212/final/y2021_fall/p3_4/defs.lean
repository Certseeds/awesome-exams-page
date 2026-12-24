module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-4 的给定对象

原题面：设 $X_1,X_2,\cdots,X_n$ 为取自总体 $X$ 的样本，
$X_1,X_2,\cdots,X_n$ 为样本观察值，总体的概率密度函数为
$$f(x)=\begin{cases}\frac{\theta}{x^{\theta+1}},&x>1,\ \theta>1,\\0,&x\le1.\end{cases}$$
求参数 $\theta$ 的矩估计量和最大似然估计量。

独立核算：
总体一阶矩
$$E(X)=\int_1^{+\infty}x\cdot\theta x^{-\theta-1}\,dx
=\theta\int_1^{+\infty}x^{-\theta}\,dx=\frac{\theta}{\theta-1}
\quad(\theta>1).$$
矩估计令样本均值 $\bar X=\frac{\theta}{\theta-1}$，解得
$\hat\theta_{\mathrm{MM}}=\frac{\bar X}{\bar X-1}$。
样本 $x_i>1$ 时似然函数与对数似然为
$$L(\theta)=\prod_{i=1}^n\theta x_i^{-\theta-1},\qquad
\ell(\theta)=n\log\theta-(\theta+1)\sum_{i=1}^n\log x_i,$$
似然方程 $\ell'(\theta)=n/\theta-\sum_i\log x_i=0$ 的解为
$\hat\theta_{\mathrm{MLE}}=\frac{n}{\sum_{i=1}^n\log x_i}$。
-/

/-- 参数为 $\theta$ 的 Pareto 型密度
$f_\theta(x)=\theta/x^{\theta+1}$（$x>1$），其它处为 $0$。 -/
noncomputable def paretoDensity (θ x : ℝ) : ℝ :=
  if 1 < x then θ / x ^ (θ + 1) else 0

/-- 由密度 $f_\theta$ 生成的测度。 -/
noncomputable def paretoMeasure (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (paretoDensity θ x))

/-- 总体一阶矩 $\mathbb E_\theta[X]=\int x\,d\mu_\theta$。 -/
noncomputable def popMean (θ : ℝ) : ℝ :=
  ∫ x, x ∂(paretoMeasure θ)

/-- 样本均值 $\bar x=\frac1n\sum_i x_i$。 -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- $\hat\theta$ 是矩估计量当且仅当 $\hat\theta>1$ 且
$E_{\hat\theta}[X]=\bar x$。 -/
noncomputable def isMomentEstimator {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Prop :=
  1 < t ∧ popMean t = sampleMean x

/-- 样本 $x$ 下的对数似然函数
$\ell(\theta)=\sum_i\log f_\theta(x_i)$。 -/
noncomputable def logLik {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (paretoDensity θ (x i))

/-- $\hat\theta$ 是最大似然估计量当且仅当 $\hat\theta>1$ 且使对数似然在
参数空间 $\theta>1$ 上取最大值。 -/
noncomputable def isMLE {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Prop :=
  1 < t ∧ ∀ θ : ℝ, 1 < θ → logLik x θ ≤ logLik x t

end

end awesome_exams.ma212.final.y2021_fall.p3_4
