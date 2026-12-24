module

public import Mathlib.Probability.ConditionalProbability -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 选择题 1-2 的给定对象

原题面：随机变量 $X$ 的可能值为 $x_1=-1$，$x_2=0$，$x_3=1$，且
$E(X)=0.1$，$D(X)=0.89$，则对应于 $x_1,x_2,x_3$ 的概率
$p_1,p_2,p_3$ 为（ ）。
(A) $p_1=0.4,p_2=0.1,p_3=0.5$；
(B) $p_1=0.1,p_2=0.1,p_3=0.5$；
(C) $p_1=0.5,p_2=0.1,p_3=0.4$；
(D) $p_1=0.4,p_2=0.5,p_3=0.5$。

独立核算：由分布律归一化 $p_1+p_2+p_3=1$，且
$E(X)=-p_1+p_3=0.1$。又
$E(X^2)=p_1+p_3$，故
$$D(X)=E(X^2)-E(X)^2=p_1+p_3-\frac{1}{100}=0.89,$$
即 $p_1+p_3=0.90$，从而 $p_3=0.5,p_1=0.4,p_2=0.1$，
正确选项为 (A)。
-/

/-- 第 1-2 题中随机变量 $X$ 的三个取值 $-1,0,1$。 -/
def xVal : Fin 3 → ℝ := ![(-1 : ℝ), (0 : ℝ), (1 : ℝ)]

/-- 由概率质量函数 $p$ 给出的期望 $\sum_i p_i x_i$。 -/
noncomputable def meanOf (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, p i * xVal i

/-- 由概率质量函数 $p$ 给出的方差
$D(X)=E[(X-E(X))^2]=\sum_i p_i (x_i-\mathbb E X)^2$。 -/
noncomputable def varOf (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, p i * (xVal i - meanOf p) ^ 2

end

end awesome_exams.ma212.final.y2021_fall.p1_2
