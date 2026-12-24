module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-3 的给定对象

原题面：
(A) 设某种原件的使用寿命 $X$ 的概率密度为
$$f(x;\theta)=\begin{cases}
  2e^{-2(x-\theta)}, & x>\theta,\\
  0, & x\le\theta,
\end{cases}$$
其中 $\theta$ 为未知参数。设 $X_1,X_2,\cdots,X_n$ 是来自总体 $X$
的样本，求参数 $\theta$ 的最大似然估计量。

(B) 设总体 $X$ 的密度函数为
$$f(x;\theta)=\begin{cases}
  \frac{2}{\theta^2}(\theta-x), & 0<x<\theta,\\
  0, & \text{其他},
\end{cases}$$
其中 $\theta>0$ 为未知参数。$X_1,X_2,\cdots,X_n$ 为来自总体 $X$
的样本，求未知参数 $\theta$ 的矩估计量。

建模约定与说明：
- (A) 题面写 $x>\theta$，而在 $\theta=x$ 这一单点处修改密度值不改变
  概率分布。为使最大似然估计在通常意义下取到最大值（标准教材对
  移位参数模型的约定），`exponentialShiftPDF` 使用非严格条件
  $\theta\le x$；若坚持严格 $x>\theta$，则似然在 $\theta$ 逼近
  $\min_i x_i$ 时取上确界而不取到，结论仍为 $\hat\theta=X_{(1)}$。
- `likelihoodA n θ x = ∏_{i} f(x_i;θ)` 是似然函数；
- `IsUniqueMLE L θhat` 表示 `θhat` 是 `L` 的唯一最大点；
- `sampleMin33 n hn x` 是样本最小值 $X_{(1)}=\min_i x_i$；
- (B) 中 `pdfB33 θ x` 为题给密度（同样在端点处取值不影响分布），
  `measureB33 θ = volume.withDensity (ofReal ∘ pdfB33 θ)` 是其概率测度，
  `firstMomentB33 θ = ∫ x ∂(measureB33 θ)` 是总体一阶原点矩；
- `sampleMean33 n x = (1/n)∑ x_i`，`momentEstimatorB33 n x = 3 * sampleMean33 n x`。
-/

/-- (A) 题移位指数型密度的核（采用非严格支撑 $\theta\le x$，
在 $x=\theta$ 单点处与题面不同，但不改变分布）。 -/
noncomputable def exponentialShiftPDF (θ x : ℝ) : ℝ :=
  if θ ≤ x then 2 * Real.exp (-2 * (x - θ)) else 0

/-- (A) 题容量 `n`、参数 `θ`、样本 `x` 的似然函数
$L(\theta)=\prod_i f(x_i;\theta)$。 -/
noncomputable def likelihoodA (n : ℕ) (θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, exponentialShiftPDF θ (x i)

/-- 样本最小值 $X_{(1)}=\min_i x_i$（`hn : 0 < n` 保证样本非空）。 -/
noncomputable def sampleMin33 (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.inf' (Finset.univ : Finset (Fin n))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- `θhat` 是似然函数 `L : ℝ → ℝ` 的唯一最大点。 -/
def IsUniqueMLE (L : ℝ → ℝ) (θhat : ℝ) : Prop :=
  (∀ θ : ℝ, L θ ≤ L θhat) ∧
  (∀ θ : ℝ, L θ = L θhat → θ = θhat)

/-- (B) 题密度函数 $f(x;\theta)=\frac{2}{\theta^2}(\theta-x)$
（$0<x<\theta$，其他为 $0$）。 -/
noncomputable def pdfB33 (θ x : ℝ) : ℝ :=
  if 0 < x ∧ x < θ then (2 / θ ^ 2) * (θ - x) else 0

/-- (B) 题参数 `θ` 对应分布测度（由 `pdfB33 θ` 密度定义）。 -/
noncomputable def measureB33 (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (pdfB33 θ x))

/-- (B) 题总体一阶原点矩 $E_\theta[X]=\int x\,d\mu_\theta$。 -/
noncomputable def firstMomentB33 (θ : ℝ) : ℝ :=
  ∫ x, x ∂(measureB33 θ)

/-- 样本均值 $\bar X=\frac1n\sum_i X_i$。 -/
noncomputable def sampleMean33 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- (B) 题矩估计量：一阶矩匹配给出的 $\hat\theta=3\bar X$。 -/
noncomputable def momentEstimatorB33 (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  3 * sampleMean33 n x

end

end awesome_exams.ma212.final.y2019_spring.p3_3
