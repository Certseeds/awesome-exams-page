module

public import awesome_exams.ma102a.midterm.y2021_spring.p6.defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Data.EReal.Inv

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p6

@[expose] public section

open Filter Topology

/-- 第 6-1 题：$f$ 在 $(0,0)$ 处沿任何单位方向 $v=(v_1,v_2)$（$v_1^2+v_2^2=1$）的方向导数
都存在，且等于 $v_1^3$（即 $(\cos\theta)^3$）。方向导数按极限
$\lim_{t\to 0,\,t\ne 0}\frac{f(tv)-f(0,0)}{t}$ 定义。 -/
abbrev p6_1_stmt : Prop :=
  ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 = 1 →
    Tendsto (fun t : ℝ => (f (t * v.1, t * v.2) - f (0, 0)) / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (v.1 ^ 3))

/-- 第 6-2 题：$f$ 在 $(0,0)$ 处不可微（不可 Fréchet 微分）。 -/
abbrev p6_2_stmt : Prop :=
  ¬ DifferentiableAt ℝ f (0, 0)

/-- 第 6 题总命题：`6-1` 与 `6-2` 的合取。 -/
abbrev p6_stmt : Prop :=
  p6_1_stmt ∧ p6_2_stmt

end

end awesome_exams.ma102a.midterm.y2021_spring.p6
