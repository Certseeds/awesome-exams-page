module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p2

@[expose] public section

/-!
# MA102a 2024 春 期末 第 2 题的给定对象

题面积分区域为
$$D=\{(x,y,z):x\ge 0,\ y\ge 0,\ z\ge 0,\ x+y+z\le 1\},$$
被积函数为 $\dfrac{1}{(2+x+y)^2}$。这里用积空间
$(\mathbb{R}\times\mathbb{R})\times\mathbb{R}$ 表示 $(x,y,z)$，
并赋予标准的 Lebesgue 体积测度。
-/

/-- 第 2 题的三维积分区域 $D$。点 `p` 的三个坐标分别为 `p.1.1`、`p.1.2`、`p.2`。 -/
def D : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.1.1 + p.1.2 + p.2 ≤ 1}

/-- 第 2 题的被积函数 $\dfrac{1}{(2+x+y)^2}$。 -/
noncomputable def integrand (p : (ℝ × ℝ) × ℝ) : ℝ :=
  1 / (2 + p.1.1 + p.1.2) ^ 2

end

end awesome_exams.ma102a.final.y2024_spring.p2
