module

public import Mathlib.Probability.Distributions.Uniform

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-9 的给定对象

原题面：设 $X$ 与 $Y$ 相互独立，$X$ 取值为 $1$ 和 $2$ 的概率均为 $0.5$，
$Y$ 取值为 $0$ 和 $1$ 的概率均为 $0.5$。令 $Z=X+Y$，求 $P(Z=2)$。

独立核算与答案：
$$P(Z=2)=P(X=1,Y=1)+P(X=2,Y=0)=0.5\cdot0.5+0.5\cdot0.5
=\frac14+\frac14=\frac12.$$

建模约定：状态空间为 `Fin 2 × Fin 2`，取 $\{0,1\}\times\{0,1\}$ 上均匀测度；
`xVal29 p = p.1 + 1` 取值 $1,2$，`yVal29 p = p.2` 取值 $0,1$，
`zVal29 p = xVal29 p + yVal29 p`。该均匀乘积测度对应 $X,Y$ 独立且各取
两值概率 $1/2$。
-/

/-- `Fin 2 × Fin 2` 上四个等可能结果的均匀概率测度。 -/
noncomputable def space29 : Measure (Fin 2 × Fin 2) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2))

/-- $X$ 的取值：第一坐标 $0,1$ 映射到 $1,2$。 -/
def xVal29 (p : Fin 2 × Fin 2) : ℝ :=
  (p.1.val : ℝ) + 1

/-- $Y$ 的取值：第二坐标 $0,1$。 -/
def yVal29 (p : Fin 2 × Fin 2) : ℝ :=
  (p.2.val : ℝ)

/-- $Z=X+Y$。 -/
def zVal29 (p : Fin 2 × Fin 2) : ℝ :=
  xVal29 p + yVal29 p

end

end awesome_exams.ma212.midterm.y2025_spring.p2_9
