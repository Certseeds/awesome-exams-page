module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p8

@[expose] public section

/-!
# MA102a 2023 春 期中 第八题 的定义与反例候选集合

原题面：
设 $D_{1}, D_{2}$ 是 $\mathbb{R}^{n}$ 中区域，$D_{1} \cap D_{2} \neq \varnothing$。
判断以下命题是否正确，若是请证明，若否请举例：
- 8-1：$D_{1} \cup D_{2}$ 是区域；
- 8-2：$D_{1} \cap D_{2}$ 是区域；
- 8-3：$D_{1} \backslash \bar{D}_{2}$ 是区域。

约定：“区域” = 非空连通开集，用 `IsOpen D ∧ IsConnected D` 表示，
其中 Mathlib 的 `IsConnected D` 定义为 `D.Nonempty ∧ IsPreconnected D`，
本身已包含非空性，无需重复书写。
-/

/-- 区域：非空连通开集（非空性由 `IsConnected` 自带）。 -/
def IsRegion {E : Type*} [TopologicalSpace E] (D : Set E) : Prop :=
  IsOpen D ∧ IsConnected D

/-- 平面 $\mathbb{R}^{2}$（坐标类型 `Fin 2 → ℝ`）挖去非正 $x$ 轴闭射线
$\{(x,0)\mid x\le 0\}$ 所得的区域：$\{p \mid 0 < p_0 \text{ 或 } p_1 \neq 0\}$。 -/
def cutNegXAxis : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | 0 < p 0 ∨ p 1 ≠ 0}

/-- 平面 $\mathbb{R}^{2}$ 挖去非负 $x$ 轴闭射线 $\{(x,0)\mid x\ge 0\}$
所得的区域：$\{p \mid p_0 < 0 \text{ 或 } p_1 \neq 0\}$。 -/
def cutPosXAxis : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | p 0 < 0 ∨ p 1 ≠ 0}

/-- 右半平面 $\{(x,y)\mid 0 < x\}$，用于 8-3 的反例。 -/
def rightHalfPlane : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | 0 < p 0}

end

end awesome_exams.ma102a.midterm.y2023_spring.p8
