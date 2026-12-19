module

public import awesome_exams.ma102a.final.y2024_spring.p8.defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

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

- 积分区域 `annulus ε` 与边界 `boundary` 见 `defs.lean`，二重积分用体积测度上的
  Bochner 集合积分表示；
- 题面只要求 $f$ 在 $D$ 内部有连续偏导数；为确保边界附近被积函数可积，这里加强为
  `C1OnNeighborhoodOfDisk f`（在 $D$ 的某个开邻域上 $C^1$）；
- 极限 $\varepsilon\to0^+$ 写作沿滤子 `𝓝[>] 0` 的 `Tendsto`。
-/

/-- 第 8 题：极限等于 $-2\pi f(0,0)$。 -/
abbrev p8_stmt : Prop :=
  ∀ (f : ℝ × ℝ → ℝ),
    C1OnNeighborhoodOfDisk f →
    (∀ p ∈ boundary, f p = 0) →
    Tendsto (fun ε : ℝ => ∫ p in annulus ε, integrand f p)
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.pi * f (0, 0)))

end

end awesome_exams.ma102a.final.y2024_spring.p8
