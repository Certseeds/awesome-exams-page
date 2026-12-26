module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_4

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-4 题的给定对象

公共题干：对 $\mathbb{R}^{n}$ 中的集合 $E$, 写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $n=3$，$E=\{(x, y, z)\in\mathbb{R}^3 \mid z^2\ge x^2+y^2\}$（闭实心双锥）。
符号含义：$E^{0}$ 为内部 `interior E`，$E^{\prime}$ 为导集（全体聚点/极限点集合）
`derivedSet E`，$\bar{E}$ 为闭包 `closure E`，$\partial E$ 为边界 `frontier E`。
-/

/-- 闭实心双锥 $E=\{(x, y, z)\in\mathbb{R}^3 \mid z^2\ge x^2+y^2\}$（$n=3$）。 -/
def E : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | p.2.2 ^ 2 ≥ p.1 ^ 2 + p.2.1 ^ 2}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_4
