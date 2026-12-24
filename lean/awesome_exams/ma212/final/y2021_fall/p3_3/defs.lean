module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 问答题 3-3 的给定对象

原题面：已知随机变量 $X$ 和 $Y$ 分别服从正态分布 $N(1,9)$ 和 $N(0,16)$，
且 $X$ 和 $Y$ 形成二维正态分布，它的相关系数
$\rho_{XY}=-\frac12$。设 $Z=\frac X3+\frac Y2$。
a) 求 $Z$ 的数学期望 $E(Z)$ 和方差 $D(Z)$。
b) 求 $X$ 与 $Z$ 的相关系数 $\rho_{XZ}$；
c) 问 $X$ 与 $Z$ 是否相关？它们也相互独立吗？为什么？

独立核算：$\mu_X=1,\sigma_X^2=9$；$\mu_Y=0,\sigma_Y^2=16$；
$\operatorname{Cov}(X,Y)=\rho_{XY}\sigma_X\sigma_Y
=-\frac12\cdot3\cdot4=-6$。
- $E(Z)=\frac13E(X)+\frac12E(Y)=\frac13$；
- $D(Z)=\frac19\cdot9+\frac14\cdot16
  +2\cdot\frac13\cdot\frac12\cdot(-6)
  =1+4-2=3$；
- $\operatorname{Cov}(X,Z)=\frac13D(X)+\frac12\operatorname{Cov}(X,Y)
  =3-3=0$，且 $D(X)=9>0,D(Z)=3>0$，故 $\rho_{XZ}=0$；
- 因 $(X,Y)$ 二维正态，$(X,Z)$ 也二维正态，而 $\operatorname{Cov}(X,Z)=0$，
  故 $X$ 与 $Z$ 不相关且相互独立。

以下用 Mathlib 的 `multivariateGaussian` 构造均值向量 $(1,0)$、协方差矩阵
$\begin{pmatrix}9&-6\\-6&16\end{pmatrix}$ 的二维正态分布测度。
-/

/-- 二维正态分布的均值向量 $(1,0)$。 -/
noncomputable def mean33 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)

/-- 二维正态分布的协方差矩阵
$\begin{pmatrix}9&-6\\-6&16\end{pmatrix}$。 -/
def cov33 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(9 : ℝ), -6; -6, 16]

/-- 具有上述均值与协方差的二维正态分布测度。 -/
noncomputable def bivar33 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian mean33 cov33

/-- 第一个坐标 $X$。 -/
def X33 (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0

/-- 第二个坐标 $Y$。 -/
def Y33 (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 1

/-- 线性组合 $Z=\frac X3+\frac Y2$。 -/
noncomputable def Z33 (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0 / 3 + z 1 / 2

/-- 在 `bivar33` 分布下 $X$ 与 $Y$ 的相关系数。 -/
noncomputable def corr33 (X Y : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ProbabilityTheory.covariance X Y bivar33 /
    Real.sqrt (ProbabilityTheory.variance X bivar33 *
      ProbabilityTheory.variance Y bivar33)

end

end awesome_exams.ma212.final.y2021_fall.p3_3
