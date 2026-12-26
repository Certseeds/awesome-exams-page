module

public import awesome_exams.ma102a.vector_calculus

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

形式化采用 `awesome_exams.ma102a.vector_calculus.SmoothDiskDomain` 表示由
$C^2$ 保定向微分同胚映射欧氏单位圆盘得到的二维光滑正则区域。该模块已在纯
Mathlib v4.36.0 下无条件证明 Green 公式 `green_theorem_smoothDiskDomain`，
不再依赖外部 `GreenData` 假设。
-/

/-- 平面点（坐标分量 `1` 为 $x$，`2` 为 $y$）。 -/
abbrev P2 := vector_calculus.P2

/-- 平面向量的标准内积。 -/
abbrev dot2 := vector_calculus.dot2

/-- 偏导数 $\partial_x f$。 -/
noncomputable abbrev partialX := vector_calculus.partialX

/-- 偏导数 $\partial_y f$。 -/
noncomputable abbrev partialY := vector_calculus.partialY

/-- 向量场 $F=(P,Q)$ 在点 $p$ 的取值。 -/
abbrev vectorField := vector_calculus.vectorField2

/-- 二维光滑正则圆盘同胚区域。 -/
abbrev SmoothDiskDomain := vector_calculus.SmoothDiskDomain

/-- 边界上的第二型曲线积分 $\oint_{\partial D}P\,dx+Q\,dy$。 -/
noncomputable def boundaryIntegral (dom : SmoothDiskDomain) (P Q : P2 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    dot2 (vectorField P Q (dom.γ t)) (dom.tangent t)

/-- Green 公式右端的二重积分
$\iint_D(\partial_x Q-\partial_y P)\,dx\,dy$。 -/
noncomputable def doubleIntegral (dom : SmoothDiskDomain) (P Q : P2 → ℝ) : ℝ :=
  ∫ p in dom.D, (partialX Q p - partialY P p)

end

end awesome_exams.ma102a.final.y2023_spring.p8
