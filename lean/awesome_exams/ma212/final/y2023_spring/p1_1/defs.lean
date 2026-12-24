module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p1_1

open Filter Topology

@[expose] public section

/-!
# MA212 2023 春 期末 选择题 1-1 的给定对象

题面给出的累积分布函数为
$$F(x)=\begin{cases}
a, & x\le 1,\\
b x\ln x+c x+d, & 1<x<e,\\
d, & x\ge e.
\end{cases}$$

这里 `cdf11 a b c d` 是上述分段函数（$e=\exp 1$）；`IsCDFContinuous11 F`
刻画“$F$ 是某个连续型随机变量的分布函数”：取值在 $[0,1]$、单调不减、连续，
且 $x\to-\infty$ 时趋于 $0$、$x\to+\infty$ 时趋于 $1$。
-/

/-- 题给分段函数 $F(x)$（参数为 $a,b,c,d$）。 -/
noncomputable def cdf11 (a b c d x : ℝ) : ℝ :=
  if x ≤ 1 then a
  else if x < Real.exp 1 then b * x * Real.log x + c * x + d
  else d

/-- 连续型随机变量分布函数的性质：取值于 $[0,1]$、单调不减、连续，
且在 $-\infty$ 处极限为 $0$、在 $+\infty$ 处极限为 $1$。 -/
def IsCDFContinuous11 (F : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1) ∧
    Monotone F ∧
    Continuous F ∧
    Tendsto F atBot (𝓝 0) ∧
    Tendsto F atTop (𝓝 1)

end

end awesome_exams.ma212.final.y2023_spring.p1_1
