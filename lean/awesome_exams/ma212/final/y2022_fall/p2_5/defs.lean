module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-5 的给定概念

原题面：设随机变量 $(X,Y)$ 在单位圆 $D:X^2+Y^2\le1$ 内服从均匀分布，
则 $X$ 和 $Y$ 的相关系数 $\rho_{XY}=\underline{\quad\quad\quad}$。

独立计算：单位圆盘面积为 $\pi$，联合密度为 $1/\pi$。由区域关于 $x$ 轴、
$y$ 轴的对称性，$E[X]=E[Y]=E[XY]=0$，故
$\operatorname{Cov}(X,Y)=E[XY]-E[X]E[Y]=0$。
此外 $E[X^2]=E[Y^2]=\frac14>0$（在极坐标下
$E[X^2]=\frac1\pi\int_0^{2\pi}\int_0^1 r^2\cos^2\theta\,r\,dr\,d\theta
=\frac14$），所以分母非零，$\rho_{XY}=0$。

形式化约定：单位圆盘上的均匀分布由 `ProbabilityTheory.cond volume unitDisk`
（即 `volume.restrict unitDisk` 归一化）定义；相关系数
`correlation X Y μ = cov[X,Y;μ] / √(Var[X;μ]·Var[Y;μ])` 严格定义。
-/

/-- 闭单位圆盘 $D=\{(x,y):x^2+y^2\le1\}$。 -/
def unitDisk : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- 单位圆盘上的均匀概率分布（平面 Lebesgue 测度限制并归一化）。 -/
noncomputable def uniformDisk : Measure (ℝ × ℝ) :=
  ProbabilityTheory.cond MeasureTheory.volume unitDisk

/-- 两个实值随机变量的相关系数
$\rho_{XY}=\dfrac{\operatorname{Cov}(X,Y)}{\sqrt{\operatorname{Var}(X)\operatorname{Var}(Y)}}$。 -/
noncomputable def correlation {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.covariance X Y μ /
    Real.sqrt (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ)

end

end awesome_exams.ma212.final.y2022_fall.p2_5
