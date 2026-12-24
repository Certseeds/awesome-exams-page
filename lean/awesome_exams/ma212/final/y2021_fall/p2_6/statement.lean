module

public import awesome_exams.ma212.final.y2021_fall.p2_6.defs
public import Mathlib.Probability.Moments.Variance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-6

原题面：设随机变量 $X$ 在区间 $[-1,2]$ 上服从均匀分布，随机变量
$Y=\begin{cases}1,&X>0,\\ 0,&X=0,\\ -1,&X<0,\end{cases}$ 则 $Y$ 的方差
$D(Y)=$ ______。

独立核算与答案：$P(X>0)=\frac23$，$P(X<0)=\frac13$，$P(X=0)=0$，
于是 $E(Y)=\frac13$，$E(Y^2)=1$，
$D(Y)=1-\frac19=\frac89$。答案为 $\frac89$。
-/

/-- 2-6 题：若 $X\sim U[-1,2]$，$Y$ 如上定义，则 $D(Y)=\frac89$。 -/
abbrev p2_6_stmt : Prop :=
  ProbabilityTheory.variance y26 (uniformInterval (-1) 2) = (8 : ℝ) / 9

end

end awesome_exams.ma212.final.y2021_fall.p2_6
