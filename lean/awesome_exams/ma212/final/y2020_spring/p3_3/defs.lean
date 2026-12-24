module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_3

@[expose] public section

open MeasureTheory

/-- 含参数 $a$ 的联合密度
$f(x,y)=\begin{cases}x^2+axy,&0\le x\le 1,\ 0\le y\le 2,\\0,&\text{其它}.\end{cases}$ -/
noncomputable def density33 (a x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 2 then x ^ 2 + a * x * y else 0

/-- 由 `density33 a` 定义的联合测度。 -/
noncomputable def jointMeasure33 (a : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (density33 a p.1 p.2))

/-- 参数 $a$ 使 `density33 a` 成为合法的概率密度：非负且对应概率测度。 -/
def ValidDensity33 (a : ℝ) : Prop :=
  (∀ x y : ℝ, 0 ≤ density33 a x y) ∧ IsProbabilityMeasure (jointMeasure33 a)

/-- 联合分布中 $X$ 的边缘分布（投影推前）。 -/
noncomputable def margX33 : Measure ℝ :=
  (jointMeasure33 (1 / 3)).map (fun p : ℝ × ℝ => p.1)

/-- 联合分布中 $Y$ 的边缘分布（投影推前）。 -/
noncomputable def margY33 : Measure ℝ :=
  (jointMeasure33 (1 / 3)).map (fun p : ℝ × ℝ => p.2)

/-- 边缘分布的乘积测度。 -/
noncomputable def productMarginals33 : Measure (ℝ × ℝ) :=
  Measure.prod margX33 margY33

/-- $X$ 与 $Y$ 相互独立：联合分布等于边缘分布的乘积。 -/
def independent33 : Prop :=
  jointMeasure33 (1 / 3) = productMarginals33

/-- 事件 $\{X+Y\ge 1\}$。 -/
def eventSumGE33 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 + p.2}

end

end awesome_exams.ma212.final.y2020_spring.p3_3
