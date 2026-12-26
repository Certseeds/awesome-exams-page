module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p1_5

@[expose] public section

/-!
# MA102a 2025 春 期中 第 1-5 题的给定对象

公共题干：对 $\mathbb{R}^{n}$ 中的集合 $E$, 写出 $E^{0}, E^{\prime}, \bar{E}, \partial E$。
本小题：$E=\{(x_{1}, x_{2}, \ldots, x_{n}): x_{1} x_{2} \ldots x_{n}=0\}$
（$n$ 个坐标超平面 $\{x_i = 0\}$ 之并，题面未写明 $n$，按 $n \ge 2$ 作答；
当 $n = 1$ 时 $E = \{0\}$ 为单点集，导集为 $\varnothing$，故命题中要求 $2 \le n$）。
符号含义：$E^{0}$ 为内部 `interior E`，$E^{\prime}$ 为导集（全体聚点集）`derivedSet E`，
$\bar{E}$ 为闭包 `closure E`，$\partial E$ 为边界 `frontier E`。
-/

/-- 坐标超平面之并 $E=\{x\in\mathbb{R}^n \mid \prod_{i:\mathrm{Fin}\,n} x_i = 0\}$。 -/
noncomputable def E (n : ℕ) : Set (Fin n → ℝ) := {x | (∏ i : Fin n, x i) = 0}

end

end awesome_exams.ma102a.midterm.y2025_spring.p1_5
