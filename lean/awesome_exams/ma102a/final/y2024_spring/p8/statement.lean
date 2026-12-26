module

public import awesome_exams.ma102a.final.y2024_spring.p8.defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p8

open MeasureTheory Filter
open scoped Topology

@[expose] public section

/-!
# MA102a 2024 春 期末 第 8 题

题面：设 $f(x,y)$ 于闭区域 $D=\{(x,y):x^2+y^2\le1\}$ 上连续，于 $D$ 内部有连续偏导数。
当 $(x,y)\in\partial D$ 时，$f(x,y)=0$。证明：
$$\lim_{\varepsilon\to0^+}\iint_{\varepsilon^2\le x^2+y^2\le1}
\frac{1}{x^2+y^2}\left(x\frac{\partial f}{\partial x}
+y\frac{\partial f}{\partial y}\right)(x,y)\,dx\,dy=-2\pi f(0,0).$$

形式化约定：

- 严格按题面仅要求 `ContinuousOn f D`（在闭圆盘上连续）与 `ContDiffOn ℝ 1 f openDisk`
  （在内部开圆盘上具有连续偏导数），不再加强为闭圆盘开邻域上的 $C^1$，从而涵盖如
  $f(x,y)=\sqrt{1-x^2-y^2}$ 等在边界不可微但满足题设的典型函数；
- 仅额外补充环形域上的 Bochner 可积性前提 `IntegrableOn (integrand f) (annulus ε) volume`
  （因 Mathlib 中 Bochner 积分对不可积函数默认取 $0$，而原题隐含该二重积分存在）；
- 极限 $\varepsilon\to0^+$ 写作沿滤子 `𝓝[>] 0` 的 `Tendsto`。
-/

/-- 第 8 题：在闭盘连续、内部 $C^1$、边界为零且环形域上可积条件下，极限等于 $-2\pi f(0,0)$。 -/
abbrev p8_stmt : Prop :=
  ∀ (f : ℝ × ℝ → ℝ),
    ContinuousOn f D →
    ContDiffOn ℝ 1 f openDisk →
    (∀ p ∈ boundary, f p = 0) →
    (∀ ε : ℝ, 0 < ε → ε < 1 → IntegrableOn (integrand f) (annulus ε) volume) →
    Tendsto (fun ε : ℝ => ∫ p in annulus ε, integrand f p)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.pi * f (0, 0)))

end

end awesome_exams.ma102a.final.y2024_spring.p8
