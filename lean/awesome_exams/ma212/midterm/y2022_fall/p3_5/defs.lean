module

public import Mathlib.MeasureTheory.Measure.Map

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-5 的给定对象

原题面：离散型随机变量 $X,Y$ 独立，$X\in\{0,1,2\}$、
$Y\in\{0,1\}$；且 $P\{X=0\}=1/6$，
$P\{X=0,Y=1\}=P\{X=1,Y=0\}=1/8$。
(1) 求 $(X,Y)$ 的联合分布律；(2) 求 $X+Y$ 的分布律。

独立核算与答案：由独立性
$P(Y=1)=P(X=0,Y=1)/P(X=0)=(1/8)/(1/6)=3/4$，
$P(Y=0)=1/4$；
$P(X=1)=P(X=1,Y=0)/P(Y=0)=(1/8)/(1/4)=1/2$，
$P(X=2)=1-1/6-1/2=1/3$。
故联合分布表为
$$\begin{array}{c|cc}
 &Y=0&Y=1\\\hline
X=0&1/24&1/8\\
X=1&1/8&3/8\\
X=2&1/12&1/4
\end{array}$$
且 $X+Y$ 的分布为
$P(0)=1/24$、$P(1)=1/4$、$P(2)=11/24$、$P(3)=1/4$。

建模约定：状态空间 `Fin 3 × Fin 2` 的第一坐标表示 $X\in\{0,1,2\}$，
第二坐标表示 $Y\in\{0,1\}$；`pX35`、`pY35` 为推得的边缘分布律，
`joint35` 为其乘积（独立）联合测度，`sumLaw35` 为和的推前测度。
-/

/-- $X$ 的边缘分布律 $(P(X=0),P(X=1),P(X=2))=(1/6,1/2,1/3)$。 -/
noncomputable def pX35 : Fin 3 → ℝ :=
  ![(1 : ℝ) / 6, (1 : ℝ) / 2, (1 : ℝ) / 3]

/-- $Y$ 的边缘分布律 $(P(Y=0),P(Y=1))=(1/4,3/4)$。 -/
noncomputable def pY35 : Fin 2 → ℝ :=
  ![(1 : ℝ) / 4, (3 : ℝ) / 4]

/-- 独立变量的联合权重。 -/
noncomputable def weight35 (p : Fin 3 × Fin 2) : ℝ :=
  pX35 p.1 * pY35 p.2

/-- 联合分布测度。 -/
noncomputable def joint35 : Measure (Fin 3 × Fin 2) :=
  ∑ p : Fin 3 × Fin 2, ENNReal.ofReal (weight35 p) • Measure.dirac p

/-- $X+Y$ 的分布测度（推前）。 -/
noncomputable def sumLaw35 : Measure ℕ :=
  joint35.map (fun p : Fin 3 × Fin 2 => (p.1 : ℕ) + (p.2 : ℕ))

end

end awesome_exams.ma212.midterm.y2022_fall.p3_5
