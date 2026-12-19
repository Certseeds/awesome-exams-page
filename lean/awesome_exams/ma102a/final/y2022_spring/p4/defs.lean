module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p4

@[expose] public section

/-!
# MA102a 2022 春 期末 第 4 题的积分区域与二重积分

原题面：计算
$$I=\iint_D(x^2y^2+xy)\,dx\,dy,\qquad
D=\{(x,y):|x|+|y|\le1\}.$$

这里用 $\mathbb{R}\times\mathbb{R}$ 上的乘积 Lebesgue 测度 `volume` 上的集合积分
`∫ p in diamond, ...` 严格表示二重积分。
-/

/-- 第 4 题的积分区域 $D=\{p\in\mathbb R^2:|x|+|y|\le1\}$。 -/
def diamond : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}

/-- 第 4 题的被积函数 $x^2y^2+xy$。 -/
noncomputable def integrand4 (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2 ^ 2 + p.1 * p.2

/-- 第 4 题的二重积分
$I=\iint_D(x^2y^2+xy)\,dx\,dy$。 -/
noncomputable def I4 : ℝ :=
  ∫ p in diamond, integrand4 p

end

end awesome_exams.ma102a.final.y2022_spring.p4
