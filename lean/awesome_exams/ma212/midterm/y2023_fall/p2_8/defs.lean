module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-8 的给定对象

原题面：设 $X$ 在 $(0,1)$ 上服从均匀分布，且给定 $X$ 时 $Y$ 在 $(0,X)$
上服从均匀分布。记 $A=\{Y\ge1/3\}$、$B=\{X\le2/3\}$，
则 $P(B\mid A)=\underline{\quad\quad\quad}$。

独立核算与答案：$(X,Y)$ 的联合密度为
$f(x,y)=\frac1x\mathbf 1_{0<y<x<1}$（$X$ 密度为 $1$，
$Y\mid X=x$ 密度为 $1/x$）。于是
$$P(A)=\int_{1/3}^1\!\int_{1/3}^x\frac1x\,dy\,dx
=\int_{1/3}^1\left(1-\frac1{3x}\right)dx
=\frac{2-\ln3}{3},$$
$$P(A\cap B)=\int_{1/3}^{2/3}\!\int_{1/3}^x\frac1x\,dy\,dx
=\int_{1/3}^{2/3}\left(1-\frac1{3x}\right)dx
=\frac{1-\ln2}{3}.$$
故
$$P(B\mid A)=\frac{P(A\cap B)}{P(A)}
=\frac{1-\ln2}{2-\ln3}.$$

建模说明：`jointMeasure28` 为区域 $0<y<x<1$ 上以密度 $1/x$ 关于
Lebesgue 测度取 `withDensity` 的概率测度；`condProb28` 为条件概率。
-/

/-- 联合密度支撑区域 $\{(x,y):0<x<1,\ 0<y<x\}$。 -/
def region28 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1}

/-- 联合概率密度 $f(x,y)=\frac1x\mathbf 1_{\text{region}}(x,y)$。 -/
noncomputable def jointDensity28 (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < p.1 then 1 / p.1 else 0

/-- $(X,Y)$ 的联合概率测度。 -/
noncomputable def jointMeasure28 : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (jointDensity28 p))

/-- 事件 $A=\{Y\ge1/3\}$。 -/
def eventA28 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 / 3 ≤ p.2}

/-- 事件 $B=\{X\le2/3\}$。 -/
def eventB28 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ 2 / 3}

/-- 条件概率 $P(B\mid A)$。 -/
noncomputable def condProb28 : ℝ :=
  jointMeasure28.real (eventA28 ∩ eventB28) / jointMeasure28.real eventA28

end

end awesome_exams.ma212.midterm.y2023_fall.p2_8
