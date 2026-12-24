module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-3 的给定对象

题面：设连续型随机变量 $X,Y$ 相互独立，密度函数分别为
$f_X(x)=1$（$0\le x\le1$，否则 $0$）与 $f_Y(y)=e^{-y}$（$y>0$，否则 $0$）。

这里定义对应的密度函数、由它们生成的测度 `μX33`、`μY33`，独立情形的联合
测度 `μJoint33 = μX33.prod μY33`，以及和 $Z=X+Y$ 的分布 `μZ33`。
`fXY33` 为联合密度的候选表达式，`fZ33` 为 $Z$ 的密度的候选表达式。
-/

/-- $X$ 的密度函数 $f_X(x)$。 -/
noncomputable def fX33 (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then 1 else 0

/-- $Y$ 的密度函数 $f_Y(y)$。 -/
noncomputable def fY33 (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-y) else 0

/-- 联合密度函数 $f_{X,Y}(x,y)$ 的候选表达式。 -/
noncomputable def fXY33 (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 ∧ 0 < y then Real.exp (-y) else 0

/-- $Z=X+Y$ 的密度函数候选表达式。 -/
noncomputable def fZ33 (z : ℝ) : ℝ :=
  if z < 0 then 0
  else if z ≤ 1 then 1 - Real.exp (-z)
  else (Real.exp 1 - 1) * Real.exp (-z)

/-- 由 $f_X$ 定义的 $X$ 的分布测度。 -/
noncomputable def μX33 : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (fX33 x))

/-- 由 $f_Y$ 定义的 $Y$ 的分布测度。 -/
noncomputable def μY33 : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (fY33 y))

/-- 独立情形下 $(X,Y)$ 的联合分布测度。 -/
noncomputable def μJoint33 : Measure (ℝ × ℝ) :=
  μX33.prod μY33

/-- $Z=X+Y$ 的分布测度（联合测度在 $(x,y)\mapsto x+y$ 下的像）。 -/
noncomputable def μZ33 : Measure ℝ :=
  μJoint33.map (fun p : ℝ × ℝ => p.1 + p.2)

end

end awesome_exams.ma212.final.y2023_spring.p3_3
