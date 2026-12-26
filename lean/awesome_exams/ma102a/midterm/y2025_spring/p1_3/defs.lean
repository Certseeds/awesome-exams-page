module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_3

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-3 题的给定对象

公共题干：对 $\mathbb{R}^{n}$ 中的集合 $E$, 写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$。
其中 $n=2$，$E=\{(x, y)\in\mathbb{R}^2 \mid x\in\mathbb{Z}, y\in\mathbb{Z}\}$（整数格点集）。
符号含义：$E^{0}$ 为内部 `interior E`，$E^{\prime}$ 为导集（全体聚点/极限点集合）
`derivedSet E`，$\bar{E}$ 为闭包 `closure E`，$\partial E$ 为边界 `frontier E`。
-/

/-- 整数格点集 $E=\{(x, y)\in\mathbb{R}^2 \mid x\in\mathbb{Z},\ y\in\mathbb{Z}\}$（$n=2$）。 -/
def E : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    p.1 ∈ Set.range (fun z : ℤ => (z : ℝ)) ∧
      p.2 ∈ Set.range (fun z : ℤ => (z : ℝ))}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_3
