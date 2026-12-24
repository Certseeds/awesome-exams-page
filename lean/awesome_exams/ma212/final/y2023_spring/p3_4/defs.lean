module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-4 的给定对象

题面：总体 $X$ 的概率密度为
$$f(x)=\begin{cases}\dfrac{2x}{\alpha^2},&0\le x\le\alpha,\\ 0,&\text{otherwise},\end{cases}$$
$\alpha>0$ 未知，$X_1,\dots,X_n$ 为样本，求 $\alpha$ 的矩估计与极大似然估计，
以及使 $k\hat\alpha_{\mathrm{MLE}}$ 无偏的常数 $k$。

本文件采用标准密度（$[0,\alpha]$ 上为 $2x/\alpha^2$，其余为 $0$）与参数空间
$\alpha>0$。`pdf34`、`popMeasure34` 为密度与分布测度；`sampleMean34`、
`sampleMax34` 为样本均值与最大值；`likelihood34` 为似然函数；
`IsMomentEstimator34`、`IsMLE34` 分别为矩估计与最大似然估计的严格定义。
-/

/-- 总体概率密度函数（$[0,\alpha]$ 上为 $2x/\alpha^2$，其余为 $0$）。 -/
noncomputable def pdf34 (alpha x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ alpha then 2 * x / alpha ^ 2 else 0

/-- 由 `pdf34 alpha` 定义的总体分布测度（当 $\alpha>0$ 时为概率测度）。 -/
noncomputable def popMeasure34 (alpha : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf34 alpha x))

/-- 总体均值 $E_\alpha[X]=\int x\,\mathrm d\mu_\alpha$。 -/
noncomputable def mean34 (alpha : ℝ) : ℝ :=
  ∫ x : ℝ, x ∂(popMeasure34 alpha)

/-- 样本均值。 -/
noncomputable def sampleMean34 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, x i

/-- 样本最大值。 -/
noncomputable def sampleMax34 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) : ℝ :=
  (Finset.univ.image x).max' (Finset.univ_nonempty.image x)

/-- 样本 $x$ 在参数 `alpha>0` 下的似然函数（参数非正时约定为 $0$）。 -/
noncomputable def likelihood34 {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (alpha : ℝ) : ℝ :=
  if 0 < alpha then ∏ i : ι, pdf34 alpha (x i) else 0

/-- `a` 是样本 `x` 的矩估计：$a>0$ 且总体均值 $E_a[X]$ 等于样本均值。 -/
def IsMomentEstimator34 {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ℝ) : Prop :=
  0 < a ∧ mean34 a = sampleMean34 x

/-- `a` 是样本 `x` 的最大似然估计：$a>0$ 且使似然在正参数中达到最大。 -/
def IsMLE34 {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ℝ) : Prop :=
  0 < a ∧ ∀ b : ℝ, 0 < b → likelihood34 x b ≤ likelihood34 x a

end

end awesome_exams.ma212.final.y2023_spring.p3_4
