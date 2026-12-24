module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_4

@[expose] public section

open MeasureTheory

/-- 含未知参数 $\theta>0$ 的密度函数
$f(x,\theta)=\begin{cases}\theta x^{\theta-1},&0<x<1,\\0,&\text{其它}.\end{cases}$ -/
noncomputable def density34 (θ x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then θ * Real.rpow x (θ - 1) else 0

/-- 由 `density34 θ` 定义的分布测度。 -/
noncomputable def measure34 (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (density34 θ x))

/-- 样本 $x_1,\dots,x_n$ 的似然函数（在参数 $\theta$ 处的值）。 -/
noncomputable def likelihood34 (n : ℕ) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∏ i : Fin n, density34 θ (x i)

/-- 最大似然估计量（由样本观察值 $x$ 给出）：
$\hat\theta_{\mathrm{MLE}}=-\frac{n}{\sum_{i=1}^n\ln x_i}$。 -/
noncomputable def mle34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  - (n : ℝ) / ∑ i : Fin n, Real.log (x i)

/-- 样本均值 $\bar x=\frac1n\sum_{i=1}^n x_i$。 -/
noncomputable def sampleMean34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- 矩估计量：由方程 $E_\theta(X)=\bar x$ 解出的估计量
$\hat\theta=\frac{\bar x}{1-\bar x}$。 -/
noncomputable def mom34 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sampleMean34 n x / (1 - sampleMean34 n x)

end

end awesome_exams.ma212.final.y2020_spring.p3_4
