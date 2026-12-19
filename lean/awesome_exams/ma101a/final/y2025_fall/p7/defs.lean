module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2025_fall.p7

open MeasureTheory
open scoped Topology

@[expose] public section

/-!
# MA101a 2025 秋 期末 第 7 题（证明题）的给定对象

原题面：$F(x) = \int_0^x e^{[y]} dy$，$G(t) = \inf_{x \ge 0} [F(x) - t x]$，
求 $\lim_{t \to +\infty} \frac{G(t)}{t \ln t}$。

形式化约定：
- $[y]$ 按取整函数 `Int.floor y` 理解，被积函数为
  `Real.exp ((Int.floor y : ℤ) : ℝ)`；
- $F(x)$ 用区间积分 `∫ y in (0:ℝ)..x, ...` 定义（与题面一致）；
- $G(t)$ 用集合 `((fun x => F x - t*x) '' Set.Ici 0)` 的下确界 `sInf` 定义；
- 极限为 `Tendsto (fun t => G t / (t * Real.log t)) atTop (𝓝 (-1))`。
-/

/-- 题面函数 $F(x)=\int_0^x e^{[y]}\,dy$。 -/
noncomputable def F (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.exp ((Int.floor y : ℤ) : ℝ)

/-- 题面函数 $G(t)=\inf_{x\ge0}(F(x)-tx)$。 -/
noncomputable def G (t : ℝ) : ℝ :=
  sInf ((fun x : ℝ => F x - t * x) '' Set.Ici (0 : ℝ))

end

end awesome_exams.ma101a.final.y2025_fall.p7
