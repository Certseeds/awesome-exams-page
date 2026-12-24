module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_4

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-4 的给定对象

题面：设随机变量 $X$ 的密度函数为
$$f(x)=\begin{cases}2x,&0<x<1,\\0,&\text{其它},\end{cases}$$
则 $P\{X\ge -1\}=$ $\underline{\quad\quad\quad}$。

这里按其密度函数构造分布测度。
-/

/-- 第 2-4 题给定的密度函数 $f(x)$。 -/
noncomputable def pdf24 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 2 * x else 0

/-- 由密度函数 `pdf24` 定义的分布测度。 -/
noncomputable def law24 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf24 x))

/-- 事件概率 $P(A)=\mu(A)$。 -/
noncomputable def prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) : ℝ :=
  P.real A

end

end awesome_exams.ma212.final.y2022_spring.p2_4
