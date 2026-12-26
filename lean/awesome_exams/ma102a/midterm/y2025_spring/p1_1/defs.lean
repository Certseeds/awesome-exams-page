module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-1 题的给定对象

公共题干：对下面 $\mathbb{R}^{n}$ 中的集合 $E$, 写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $n=2$，$E=\{(x, y): x^{2}+y^{2}<1\}$（单位开圆盘）。
符号含义：$E^{0}$ 为内部 `interior E`，$E^{\prime}$ 为导集（全体聚点/极限点集合）
`derivedSet E`（定义为 `{x | AccPt x (𝓟 E)}`，与去心邻域聚点等价，不是边界也不是闭包），
$\bar{E}$ 为闭包 `closure E`，$\partial E$ 为边界 `frontier E`。
-/

/-- 单位开圆盘 $E=\{(x, y)\in\mathbb{R}^2 \mid x^2+y^2<1\}$（$n=2$）。 -/
def E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_1
