module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p4

@[expose] public section

/-- 第 4-1 题给定的点集 $E = \{(r\cos\theta, r\sin\theta) \mid 0<r<1,\ 0<\theta<2\pi\}$，
即单位开圆盘去掉正实轴上的闭开线段 $[0,1)\times\{0\}$。 -/
def E1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ r θ : ℝ, 0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < 2 * Real.pi ∧
    p.1 = r * Real.cos θ ∧ p.2 = r * Real.sin θ}

/-- 第 4-2 题给定的点集：$(x, y)$ 满足 $x$ 或 $y$ 为无理数，且 $|x|<1,\ |y|<1$。 -/
def E2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (Irrational p.1 ∨ Irrational p.2) ∧ |p.1| < 1 ∧ |p.2| < 1}

end

end awesome_exams.ma102a.midterm.y2021_spring.p4
