module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p5

@[expose] public section

/-!
# 第五大题（直线上的正交投影）

直线 `L` 是平面 `x₁ + x₂ + x₃ = 0` 与 `2x₁ - x₂ - 2x₃ = 0` 的交线。
`L` 的方向向量可取 `d = (1, -4, 3)`，向量 `b = (1, 0, 1)` 在 `L` 上的正交投影为
`(b·d / d·d) • d = (4/26) • d = (2/13, -8/13, 6/13)`。
-/

/-- 直线 `L`：两个给定平面的交线。 -/
def lineL : Set (Fin 3 → ℝ) :=
  {q | q 0 + q 1 + q 2 = 0 ∧ 2 * q 0 - q 1 - 2 * q 2 = 0}

/-- 被投影向量 `b = (1, 0, 1)`。 -/
def vecB : Fin 3 → ℝ := ![1, 0, 1]

/-- `p` 是 `b` 在直线 `L` 上的正交投影：
`p ∈ L` 且残差 `b - p` 与 `L` 中所有向量正交。 -/
def IsOrthProj (p : Fin 3 → ℝ) : Prop :=
  p ∈ lineL ∧ ∀ q ∈ lineL, ∑ i : Fin 3, (vecB i - p i) * q i = 0

/-- 第五大题：正交投影存在且唯一，等于 `(2/13, -8/13, 6/13)`。 -/
abbrev p5_stmt : Prop :=
  ∀ p : Fin 3 → ℝ, IsOrthProj p ↔ p = ![2/13, -8/13, 6/13]

end

end awesome_exams.ma103.midterm.y2022_fall.p5
