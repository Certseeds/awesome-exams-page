module

public import awesome_exams.ma102a.midterm.y2024_spring.p8.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p8

@[expose] public section

open Filter Topology

/-!
# MA102a 2024 春 期中 第八题命题

参考答案 8-1 取单位方向 $u=(\cos\theta,\sin\theta)$，得到方向导数
$\lim_{t\to0}\frac{f(tu)}{t}=\cos^{2}\theta\sin\theta$。
这里以任意满足 $u_1^{2}+u_2^{2}=1$ 的单位向量表述（取 $u=(\cos\theta,\sin\theta)$
即参考答案的 $\cos^{2}\theta\sin\theta$）。
-/

/-- 第 8-1 题：$f$ 在 $(0,0)$ 处沿任意单位方向 $u=(u_1,u_2)$ 的方向导数都存在，
且等于 $u_1^{2}u_2$（单位圆参数化下即 $\cos^{2}\theta\sin\theta$）。 -/
abbrev p8_1_stmt : Prop :=
  ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
    Tendsto (fun t : ℝ => (f (t * u.1, t * u.2) - f (0, 0)) / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (u.1 ^ 2 * u.2))

/-- 第 8-2 题：$f$ 在 $(0,0)$ 处不可微（不可 Fréchet 微分）。 -/
abbrev p8_2_stmt : Prop :=
  ¬ DifferentiableAt ℝ f (0, 0)

/-- 第八题总命题：`8-1` 与 `8-2` 的合取。 -/
abbrev p8_stmt : Prop :=
  p8_1_stmt ∧ p8_2_stmt

end

end awesome_exams.ma102a.midterm.y2024_spring.p8
