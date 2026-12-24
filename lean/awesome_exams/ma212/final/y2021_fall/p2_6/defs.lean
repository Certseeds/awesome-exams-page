module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-6 的给定对象

原题面：设随机变量 $X$ 在区间 $[-1,2]$ 上服从均匀分布，随机变量
$Y=\begin{cases}1,&X>0,\\ 0,&X=0,\\ -1,&X<0,\end{cases}$ 则 $Y$ 的方差
$D(Y)=$ ______。

独立核算：$X$ 在 $[-1,2]$ 上均匀分布，落在 $(0,2]$ 的概率为 $\frac23$，
落在 $[-1,0)$ 的概率为 $\frac13$，$P(X=0)=0$。故
$E(Y)=\frac23\cdot1+\frac13\cdot(-1)=\frac13$，
$E(Y^2)=\frac23+\frac13=1$，
$D(Y)=E(Y^2)-E(Y)^2=1-\frac19=\frac89$。
-/

/-- 区间 $[a,b]$ 上的均匀分布测度（$b>a$ 时为概率测度）：
归一化的 Lebesgue 限制测度。 -/
noncomputable def uniformInterval (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

/-- 第 2-6 题中由 $X$ 定义的随机变量
$Y=\begin{cases}1,&X>0,\\0,&X=0,\\-1,&X<0.\end{cases}$ -/
noncomputable def y26 (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

end

end awesome_exams.ma212.final.y2021_fall.p2_6
