module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-5 的给定对象

题面：$(X,Y)$ 的联合分布律为
$P(0,0)=1/4,\ P(0,1)=1/4,\ P(1,0)=0,\ P(1,1)=1/2$，
求联合分布函数在 $(1/2,1)$ 处的值 $F(1/2,1)$。

答案：$1/2$。$F(1/2,1)=P(X\le1/2,\ Y\le1)
=P(X=0,\ Y=0\text{ 或 }1)=1/4+1/4=1/2$。
-/

/-- 联合分布律各结果的概率权重（布尔坐标表示取值 $0,1$）。 -/
noncomputable def pmfWeight25 (ω : Bool × Bool) : ℝ :=
  if ω.1 then (if ω.2 then 1 / 2 else 0) else 1 / 4

/-- 有限概率测度 $P(X=i,Y=j)=\mathrm{pmfWeight25}(i,j)$。 -/
noncomputable def jointMeasure25 : Measure (Bool × Bool) :=
  ∑ ω : Bool × Bool, ENNReal.ofReal (pmfWeight25 ω) • Measure.dirac ω

/-- $X$ 的取值（$0$ 或 $1$）。 -/
def xVal25 (ω : Bool × Bool) : ℝ :=
  if ω.1 then 1 else 0

/-- $Y$ 的取值（$0$ 或 $1$）。 -/
def yVal25 (ω : Bool × Bool) : ℝ :=
  if ω.2 then 1 else 0

/-- 联合分布函数 $F(x,y)=P(X\le x,\ Y\le y)$。 -/
noncomputable def cdf25 (x y : ℝ) : ℝ :=
  jointMeasure25.real {ω : Bool × Bool | xVal25 ω ≤ x ∧ yVal25 ω ≤ y}

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_5
