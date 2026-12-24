module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p1_1

@[expose] public section

open MeasureTheory

/-- 分布函数的严格定义：存在实数轴上的概率测度 `μ`，使得
`F x = μ.real (Set.Iic x)` 对所有 `x : ℝ` 成立。 -/
def IsDF (F : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x : ℝ, F x = μ.real (Set.Iic x)

/-- 选项 (A) 给定的函数 $F_1(x)=\frac{1}{1+x^2}$。 -/
noncomputable def F1 (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

/-- 选项 (B) 给定的函数
$F_2(x)=\begin{cases}\frac{x}{1+x}, & x>0,\\ 0, & x\leq 0.\end{cases}$ -/
noncomputable def F2 (x : ℝ) : ℝ := if 0 < x then x / (1 + x) else 0

/-- 选项 (C) 给定的函数 $F_3(x)=e^{-x}$。 -/
noncomputable def F3 (x : ℝ) : ℝ := Real.exp (-x)

/-- 选项 (D) 给定的函数
$F_4(x)=\frac{3}{4}+\frac{1}{2\pi}\arctan x$。 -/
noncomputable def F4 (x : ℝ) : ℝ := 3 / 4 + Real.arctan x / (2 * Real.pi)

end

end awesome_exams.ma212.final.y2020_spring.p1_1
