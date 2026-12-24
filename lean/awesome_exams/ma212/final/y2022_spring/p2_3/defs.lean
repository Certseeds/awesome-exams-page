module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-3 的给定对象

题面：设随机变量 $X$ 的密度函数为
$$f(x)=\begin{cases}e^{-x},&x>0\\0,&x\le 0\end{cases},$$
则条件概率 $p\{X\le 2\mid X\ge 1\}=$ $\underline{\quad\quad\quad}$。

这里按其密度函数构造测度
`volume.withDensity (fun x => ofReal (if 0 < x then exp (-x) else 0))`。
-/

/-- 第 2-3 题给定的密度函数 $f(x)$。 -/
noncomputable def pdf23 (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x) else 0

/-- 由密度函数 `pdf23` 定义的分布测度。 -/
noncomputable def law23 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdf23 x))

/-- 事件概率 $P(A)=\mu(A)$。 -/
noncomputable def prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) : ℝ :=
  P.real A

/-- 条件概率 $P(A\mid B)=\dfrac{P(A\cap B)}{P(B)}$。 -/
noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

end

end awesome_exams.ma212.final.y2022_spring.p2_3
