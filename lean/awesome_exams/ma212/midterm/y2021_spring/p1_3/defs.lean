module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 春 期中 选择题 1-3 的给定对象

原题面：设随机变量 $X\sim N(0,4)$、$Y\sim N(1,4)$ 且相互独立，则 $X-Y$
服从（ ）
(A) $N(-1,0)$；(B) $N(-1,32)$；(C) $N(-1,8)$；(D) $N(1,8)$。

独立核算与答案：题中正态分布记号 $N(\mu,\sigma^2)$ 的第二参数为方差。
独立正态变量之线性组合仍为正态，均值相减、方差相加：
$$X-Y\sim N(0-1,\ 4+4)=N(-1,8).$$
故正确选项为 (C)。

建模约定：Mathlib 的 `gaussianReal μ v` 第二参数 `v : ℝ≥0` 是**方差**，
因此 $N(0,4)=\texttt{gaussianReal 0 4}$，$N(1,4)=\texttt{gaussianReal 1 4}$。
`diffLaw13` 是乘积测度在 $(x,y)\mapsto x-y$ 下的推前分布。
-/

/-- 独立 $X\sim N(0,4)$、$Y\sim N(1,4)$ 的联合分布测度。 -/
noncomputable def normalPair13 : Measure (ℝ × ℝ) :=
  (gaussianReal (0 : ℝ) (4 : ℝ≥0)).prod (gaussianReal (1 : ℝ) (4 : ℝ≥0))

/-- 差 $X-Y$ 的分布（推前测度）。 -/
noncomputable def diffLaw13 : Measure ℝ :=
  normalPair13.map (fun p : ℝ × ℝ => p.1 - p.2)

end

end awesome_exams.ma212.midterm.y2021_spring.p1_3
