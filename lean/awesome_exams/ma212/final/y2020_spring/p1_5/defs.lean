module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_5

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- 来自 $N(\mu,\sigma^2)$（`gaussianReal mean v`，其中 `v` 为方差）的
容量为 $n$ 的独立同分布样本的乘积测度。 -/
noncomputable def productGaussian15 (n : ℕ) (mean : ℝ) (v : ℝ≥0) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal mean v)

/-- 样本相邻差平方和：对样本 $x_0,\dots,x_m$（共 $m+1$ 个观测，
对应原题中的容量 $n=m+1$），定义
$\sum_{i=0}^{m-1}(x_{i+1}-x_i)^2$。 -/
def diffSquares15 (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2

end

end awesome_exams.ma212.final.y2020_spring.p1_5
