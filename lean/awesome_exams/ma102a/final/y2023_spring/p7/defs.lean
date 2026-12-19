module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Continuity.Init

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p7

@[expose] public section

noncomputable section

/-!
# MA102a 2023 春 期末 第 7 题的给定对象

题面：设 $E\subset\mathbb{R}^2$ 是平面上有界点集，$E$ 由至多可数个点构成。
证明：若 $E$ 的导集 $E'$ 为有限集，则 $E$ 是零面积集。

这里“零面积集”按本课程常用的有限矩形覆盖定义：对任意 $\varepsilon>0$，
存在有限个闭矩形（允许退化）的并覆盖 $E$，且这些矩形面积之和小于 $\varepsilon$。
导集 $E'$ 使用 Mathlib 的 `derivedSet`（即 $E$ 的所有聚点之集）。
-/

/-- 平面点（坐标分量 `1` 为 $x$，`2` 为 $y$）。 -/
abbrev P2 := ℝ × ℝ

/-- 坐标轴平行的闭矩形。 -/
structure Rect where
  x1 : ℝ
  x2 : ℝ
  y1 : ℝ
  y2 : ℝ
  deriving DecidableEq

/-- 矩形有效（上下界不颠倒）。 -/
def Rect.Valid (r : Rect) : Prop :=
  r.x1 ≤ r.x2 ∧ r.y1 ≤ r.y2

/-- 矩形面积 $(x_2-x_1)(y_2-y_1)$。 -/
def Rect.area (r : Rect) : ℝ :=
  (r.x2 - r.x1) * (r.y2 - r.y1)

/-- 矩形所表示的闭点集。 -/
def Rect.points (r : Rect) : Set P2 :=
  {p | r.x1 ≤ p.1 ∧ p.1 ≤ r.x2 ∧ r.y1 ≤ p.2 ∧ p.2 ≤ r.y2}

/-- 有限矩形覆盖意义下的零面积集。 -/
def ZeroArea (E : Set P2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset Rect,
    (∀ r ∈ s, Rect.Valid r) ∧
      E ⊆ ⋃ r ∈ s, Rect.points r ∧
      (∑ r ∈ s, Rect.area r) < ε

/-- 以 `c` 为中心、半边长 `δ` 的开正方形。 -/
def openSquare (c : P2) (δ : ℝ) : Set P2 :=
  {p | |p.1 - c.1| < δ ∧ |p.2 - c.2| < δ}

/-- 以 `c` 为中心、半边长 `δ` 的闭矩形。 -/
def closedRect (c : P2) (δ : ℝ) : Rect :=
  { x1 := c.1 - δ, x2 := c.1 + δ, y1 := c.2 - δ, y2 := c.2 + δ }

end

end

end awesome_exams.ma102a.final.y2023_spring.p7
