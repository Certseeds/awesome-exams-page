module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-2 的给定对象

原题面：设随机变量 $X$ 的概率密度为
$$f_X(x)=\begin{cases}
  \frac12, & -1<x<0,\\
  \frac14, & 0\le x<2,\\
  0, & \text{其它}.
\end{cases}$$
令 $Y=X^2$，$F(x,y)$ 为二维随机变量 $(X,Y)$ 的分布函数，求：
(A) $Y$ 的概率密度 $f_Y(y)$；
(B) $\operatorname{Cov}(X,Y)$；
(C) $F(-\frac12,4)$。

建模约定：
- `fX32` 是题面给出的密度（逐点定义；端点取值不影响测度），
  `μX32 = volume.withDensity (ofReal ∘ fX32)` 是 $X$ 的严格分布测度
  （可直接验证密度积分为 $\frac12\cdot1+\frac14\cdot2=1$）；
- `μY32` 由推导出的 $Y$ 的密度 `fY32` 以同样方式定义；
- `jointCDF32 t s = P(X≤t, X²≤s)`，即二维随机变量 $(X,Y)=(X,X^2)$
  的联合分布函数 $F(t,s)$ 的严格定义；
- 协方差用 `ProbabilityTheory.covariance` 严格定义。
-/

/-- 题给 $X$ 的概率密度函数。 -/
noncomputable def fX32 (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 0 then 1 / 2
  else if 0 ≤ x ∧ x < 2 then 1 / 4
  else 0

/-- $X$ 的分布测度（由 `fX32` 的密度定义）。 -/
noncomputable def μX32 : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (fX32 x))

/-- 推导出的 $Y=X^2$ 的密度：
$$f_Y(y)=\begin{cases}
  \dfrac{3}{8\sqrt y}, & 0<y<1,\\
  \dfrac{1}{8\sqrt y}, & 1\le y<4,\\
  0, & \text{其它}.
\end{cases}$$ -/
noncomputable def fY32 (y : ℝ) : ℝ :=
  if 0 < y ∧ y < 1 then 3 / (8 * Real.sqrt y)
  else if 1 ≤ y ∧ y < 4 then 1 / (8 * Real.sqrt y)
  else 0

/-- $Y=X^2$ 的分布测度（由 `fY32` 的密度定义）。 -/
noncomputable def μY32 : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (fY32 y))

/-- 二维随机变量 $(X,Y)=(X,X^2)$ 的分布函数
$F(t,s)=P(X\le t,\ X^2\le s)$。 -/
noncomputable def jointCDF32 (t s : ℝ) : ℝ :=
  μX32.real {x : ℝ | x ≤ t ∧ x ^ 2 ≤ s}

end

end awesome_exams.ma212.final.y2019_spring.p3_2
