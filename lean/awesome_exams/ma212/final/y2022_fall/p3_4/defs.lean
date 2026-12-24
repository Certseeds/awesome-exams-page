module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p3_4

open MeasureTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 解答题 3-4 的给定概念

原题面：已知总体 $X$ 的密度函数为
$$f(x)=\begin{cases}\sqrt\theta\,x^{\sqrt\theta-1},&0\le x\le1,\ \theta>0,\\
0,&\text{otherwise,}\end{cases}$$
其中 $\theta$ 为未知参数。设 $X_1,X_2,\cdots,X_n$ 为总体的一个样本，
$x_1,x_2,\cdots,x_n$ 为相应的样本值。
(1) 求未知参数 $\theta$ 的矩估计量和矩估计值；
(2) 求未知参数 $\theta$ 的最大似然估计值。

独立计算：记 $m=\bar X=\frac1n\sum_i X_i$（或样本值均值）。
先求总体均值：令 $\alpha=\sqrt\theta>0$，则
$$E_\theta[X]=\int_0^1 x\cdot\alpha x^{\alpha-1}dx
=\frac{\alpha}{\alpha+1}=\frac{\sqrt\theta}{\sqrt\theta+1}.$$
解矩方程 $m=\frac{\sqrt\theta}{\sqrt\theta+1}$ 得
$\sqrt\theta=\frac{m}{1-m}$，故
$$\hat\theta=\left(\frac{\bar X}{1-\bar X}\right)^2,\qquad
\hat\theta_{\text{值}}=\left(\frac{\bar x}{1-\bar x}\right)^2.$$
再求最大似然估计：当 $0<x_i<1$ 时似然函数
$$L(\theta)=\prod_{i=1}^n\sqrt\theta\,x_i^{\sqrt\theta-1}
=\theta^{n/2}\Bigl(\prod_i x_i\Bigr)^{\sqrt\theta-1},$$
对数似然
$$\ell(\theta)=\frac n2\log\theta+(\sqrt\theta-1)\sum_i\log x_i,$$
令导数为零得 $\frac{n}{2\theta}+\frac{1}{2\sqrt\theta}\sum_i\log x_i=0$，
即 $\sqrt\theta=-n/\sum_i\log x_i$，故最大似然估计值为
$$\hat\theta_{\mathrm{MLE}}=\frac{n^2}{\left(\sum_{i=1}^n\log x_i\right)^2}.$$

形式化约定：`popPDF34` 是题面密度函数，`popMeasure34` 为相应测度，
`likelihood34` 为样本似然；`IsMLE34` 刻画正参数上的最大似然估计。
-/

/-- 3-4 的总体密度函数 $f_\theta(x)=\sqrt\theta\,x^{\sqrt\theta-1}$（$0\le x\le1$）。 -/
noncomputable def popPDF34 (θ x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then Real.sqrt θ * Real.rpow x (Real.sqrt θ - 1) else 0

/-- 由密度 `popPDF34` 诱导的总体分布测度。 -/
noncomputable def popMeasure34 (θ : ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x : ℝ => ENNReal.ofReal (popPDF34 θ x))

/-- 样本 $x_1,\dots,x_n$ 在参数 $\theta$ 下的似然函数。 -/
noncomputable def likelihood34 (n : ℕ) (xs : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∏ i : Fin n, popPDF34 θ (xs i)

/-- $\hat\theta$ 是给定样本下的最大似然估计：
$\hat\theta>0$ 且似然函数在所有 $\theta>0$ 上于 $\hat\theta$ 处取最大值。 -/
noncomputable def IsMLE34 (n : ℕ) (xs : Fin n → ℝ) (θhat : ℝ) : Prop :=
  0 < θhat ∧ ∀ θ : ℝ, 0 < θ → likelihood34 n xs θ ≤ likelihood34 n xs θhat

/-- 样本均值 $\bar x=\frac1n\sum_i x_i$。 -/
noncomputable def sampleMean (n : ℕ) (xs : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, xs i

end

end awesome_exams.ma212.final.y2022_fall.p3_4
