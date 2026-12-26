module

public import Mathlib.MeasureTheory.Measure.Dirac.Def

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-5 的给定对象

原题面：离散型随机变量 $(X,Y)$ 的联合分布律为
$$P(X=x,Y=y)=\frac{x+y}{30},\qquad x=0,1,2,3;\ y=0,1,2.$$
求 $P(X>Y)$ 的值。

独立核算与答案：先核对归一化：
$$\sum_{x=0}^{3}\sum_{y=0}^{2}\frac{x+y}{30}
=\frac{(6+4\cdot0)+(6+4\cdot1)+(6+4\cdot2)}{30}=1.$$
事件 $X>Y$ 的结果为
$y=0$ 时 $x=1,2,3$（权重和 $6$）、$y=1$ 时 $x=2,3$（权重和 $7$）、
$y=2$ 时 $x=3$（权重 $5$），总权重 $18$，故
$$P(X>Y)=\frac{18}{30}=\frac35.$$
故选 (C)。

建模约定：状态空间 `Fin 4 × Fin 3` 的第一坐标表示 $x\in\{0,1,2,3\}$，
第二坐标表示 $y\in\{0,1,2\}$，权重为 $(x+y)/30$。
-/

/-- 联合分布律的权重 $(x+y)/30$。 -/
noncomputable def weight15 (p : Fin 4 × Fin 3) : ℝ :=
  (((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ)) / 30

/-- 联合分布测度。 -/
noncomputable def joint15 : Measure (Fin 4 × Fin 3) :=
  ∑ p : Fin 4 × Fin 3, ENNReal.ofReal (weight15 p) • Measure.dirac p

/-- 状态对应的 $X$ 取值。 -/
noncomputable def xVal15 (p : Fin 4 × Fin 3) : ℝ := ((p.1 : ℕ) : ℝ)

/-- 状态对应的 $Y$ 取值。 -/
noncomputable def yVal15 (p : Fin 4 × Fin 3) : ℝ := ((p.2 : ℕ) : ℝ)

end

end awesome_exams.ma212.midterm.y2022_fall.p1_5
