module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p8

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA102a 2023 春 期末 第 8 题的给定对象

题面：设 $F:\mathbb{R}^2\to\mathbb{R}^2$，$F=(P,Q)$，$P,Q$ 具有连续的偏导数。
$D$ 为 $\mathbb{R}^2$ 中有界区域，边界 $\partial D$ 为光滑曲线，定向为正向。
如果
$$\frac{\partial P}{\partial y}(x,y)\ge \frac{\partial Q}{\partial x}(x,y),\quad
\forall (x,y)\in D,$$
并且存在 $(x_0,y_0)\in D$ 使不等式严格，试证明存在点 $(x^*,y^*)\in\partial D$，
在此点 $F$ 与 $\partial D$ 的切向量（沿曲线定向方向）夹角 $\theta<\frac\pi2$。

**符号说明（原题笔误）：** 按上述不等号方向，Green 公式给出
$$\oint_{\partial D}P\,dx+Q\,dy=\iint_D\Bigl(\frac{\partial Q}{\partial x}
-\frac{\partial P}{\partial y}\Bigr)\,dx\,dy\le 0$$
且在严格点处积分严格小于 $0$，故只能推出存在边界点使
$F\cdot T<0$（即 $\theta>\frac\pi2$）。圆盘上取 $P=y,Q=0$ 是题面
$\theta<\pi/2$ 结论的反例。若要把结论改为 $\theta<\pi/2$，需将不等式反向。
故本文件把题面的错误结论与正确结论分开记录：
- `p8_obtuse_stmt`：在题面原不等式下，存在边界点使 $\theta>\frac\pi2$（$F\cdot T<0$）；
- `p8_acute_reversed_stmt`：在不等式反向时，存在边界点使 $\theta<\frac\pi2$（$F\cdot T>0$）；
- `p8_stmt` 为这两个正确命题的合取。

形式化中把光滑正向边界参数化为 $t\mapsto \gamma(t)$（$0\le t\le2\pi$），
切向量为 $\gamma'(t)$，并用 `GreenData` 记录 Green 公式
$$\oint_{\partial D}P\,dx+Q\,dy=\iint_D(\partial_x Q-\partial_y P)\,dx\,dy,$$
以及 $P,Q$ 偏导数的连续性与可积性。Mathlib 中没有一般光滑区域上的
Green 公式，因此将 Green 公式作为 `GreenData` 的条件显式编码。
-/

/-- 平面点（坐标分量 `1` 为 $x$，`2` 为 $y$）。 -/
abbrev P2 := ℝ × ℝ

/-- 平面向量的标准内积。 -/
def dot2 (u v : P2) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- 偏导数 $\partial_x f$。 -/
noncomputable def partialX (f : P2 → ℝ) (p : P2) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- 偏导数 $\partial_y f$。 -/
noncomputable def partialY (f : P2 → ℝ) (p : P2) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- 向量场 $F=(P,Q)$ 在点 $p$ 的取值。 -/
noncomputable def vectorField (P Q : P2 → ℝ) (p : P2) : P2 :=
  (P p, Q p)

/-- 光滑正向边界曲线的数据。 -/
structure BoundaryData where
  D : Set P2
  γ : ℝ → P2
  tangent : ℝ → P2
  D_open : IsOpen D
  D_bounded : Bornology.IsBounded D
  D_connected : IsConnected D
  γ_periodic : γ 0 = γ (2 * Real.pi)
  γ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    HasDerivAt γ (tangent t) t
  γ_on_boundary : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    γ t ∈ frontier D

/-- 边界上的第二型曲线积分 $\oint_{\partial D}P\,dx+Q\,dy$。 -/
noncomputable def boundaryIntegral (bd : BoundaryData) (P Q : P2 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    dot2 (vectorField P Q (bd.γ t)) (bd.tangent t)

/-- Green 公式右端的二重积分
$\iint_D(\partial_x Q-\partial_y P)\,dx\,dy$。 -/
noncomputable def doubleIntegral (bd : BoundaryData) (P Q : P2 → ℝ) : ℝ :=
  ∫ p in bd.D, (partialX Q p - partialY P p)

/-- 第 8 题的分析假设与 Green 公式：
$P,Q$ 的偏导数连续、相关函数可积，且 Green 公式成立。 -/
structure GreenData (bd : BoundaryData) (P Q : P2 → ℝ) : Prop where
  cont_Px : ContinuousOn (partialX P) bd.D
  cont_Py : ContinuousOn (partialY P) bd.D
  cont_Qx : ContinuousOn (partialX Q) bd.D
  cont_Qy : ContinuousOn (partialY Q) bd.D
  integrable : IntegrableOn (fun p => partialX Q p - partialY P p) bd.D volume
  green : boundaryIntegral bd P Q = doubleIntegral bd P Q

end

end awesome_exams.ma102a.final.y2023_spring.p8
