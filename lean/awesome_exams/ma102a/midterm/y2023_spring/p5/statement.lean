module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity.Finset
public import awesome_exams.ma102a.midterm.y2023_spring.p5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p5

@[expose] public section

/-!
# MA102a 2023 春 期中 第五题

原题面：
- 5-1：计算空间曲线 $(ae^{-t}\cos t,ae^{-t}\sin t,bt)$（$a>0,b>0$）上
  每一点处的切向量和曲率。
- 5-2：写出曲面 $z=6-\frac{x^2}{a^2}-\frac{y^2}{b^2}$ 在点 $(a,b,4)$ 处的切平面方程。

参考答案核对：
- 5-1：`tangent5` 是 `curve5` 对 $t$ 的导数，模长为 $\sqrt{2a^2e^{-2t}+b^2}
  =e^{-t}\sqrt{2a^2+b^2e^{2t}}$；单位切向量为 `unitTangent5`（即 $\mathbf r'/\|\mathbf r'\|$）；
  曲率 `curvature5` 等于
  $\dfrac{2ae^t\sqrt{a^2+b^2e^{2t}}}{\sqrt{2a^2+b^2e^{2t}}\,^3}$
  （其中分母写作平方根的三次方以避免实数幂 `rpow`，与 $(2a^2+b^2e^{2t})^{3/2}$ 等价）。
- 5-2：点 $(a,b,4)$ 在曲面上（`surfF5 a b (a,b,4) = 0`），由 `fderiv` 定义的
  切平面 `tangentPlane5` 同时等于点法式与化简标准形给出的平面点集：
  $\frac2a(x-a)+\frac2b(y-b)+(z-4)=0 \iff \frac{2x}a+\frac{2y}b+z=8$。
-/

/-- 第 5-1 题：切向量（求导关系与模长）、单位切向量与曲率公式（$a>0,b>0$）。 -/
abbrev p5_1_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ t : ℝ,
    deriv (fun s : ℝ => curve5 a b s) t = tangent5 a b t ∧
      norm3 (tangent5 a b t) =
        Real.sqrt (2 * a ^ 2 * Real.exp (-2 * t) + b ^ 2) ∧
      norm3 (tangent5 a b t) =
        Real.exp (-t) * Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t)) ∧
      unitTangent5 a b t =
        ((tangent5 a b t).1 / norm3 (tangent5 a b t),
          (tangent5 a b t).2.1 / norm3 (tangent5 a b t),
          (tangent5 a b t).2.2 / norm3 (tangent5 a b t)) ∧
      curvature5 a b t =
        (2 * a * Real.exp t * Real.sqrt (a ^ 2 + b ^ 2 * Real.exp (2 * t))) /
          (Real.sqrt (2 * a ^ 2 + b ^ 2 * Real.exp (2 * t))) ^ 3

/-- 第 5-2 题：点 $(a,b,4)$ 在曲面上，切平面方程为
$\frac2a(x-a)+\frac2b(y-b)+(z-4)=0$，等价于 $\frac{2x}a+\frac{2y}b+z=8$。 -/
abbrev p5_2_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    surfF5 a b (a, b, 4) = 0 ∧
      tangentPlane5 a b =
        {p : ℝ × ℝ × ℝ |
          2 / a * (p.1 - a) + 2 / b * (p.2.1 - b) + (p.2.2 - 4) = 0} ∧
      tangentPlane5 a b =
        {p : ℝ × ℝ × ℝ | 2 * p.1 / a + 2 * p.2.1 / b + p.2.2 = 8}

/-- 第五题总命题：5-1 与 5-2 的合取。 -/
abbrev p5_stmt : Prop :=
  p5_1_stmt ∧ p5_2_stmt

end

end awesome_exams.ma102a.midterm.y2023_spring.p5
