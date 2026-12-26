module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_3

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2019 春 期中 判断题 1-3

原题面：若 $f(x,y)$ 在 $(x_0,y_0)$ 处两个一阶偏导数 $f_x,f_y$ 存在，
则 $\lim\limits_{x\to x_0}f(x,y_0)=
\lim\limits_{y\to y_0}f(x_0,y)=f(x_0,y_0)$。

答案：**对**。偏导数 $f_x(x_0,y_0)$ 存在即一元切片
$t\mapsto f(t,y_0)$ 在 $x_0$ 处可导，从而在该点连续，故
$\lim_{x\to x_0}f(x,y_0)=f(x_0,y_0)$；同理对 $y$ 方向成立。

形式化约定：
- 偏导存在用一元切片函数的 `DifferentiableAt` 表示；
- 两方向极限等式用 `Tendsto` 到 `𝓝 (f (x₀, y₀))` 表示，
  合取成一命题。
-/

/-- 第 1-3 题（判断为真）：两偏导存在蕴含两条坐标方向切片均连续。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ),
    DifferentiableAt ℝ (fun t : ℝ => f (t, y₀)) x₀ →
    DifferentiableAt ℝ (fun s : ℝ => f (x₀, s)) y₀ →
    Tendsto (fun x : ℝ => f (x, y₀)) (𝓝 x₀) (𝓝 (f (x₀, y₀))) ∧
      Tendsto (fun y : ℝ => f (x₀, y)) (𝓝 y₀) (𝓝 (f (x₀, y₀)))

end

end awesome_exams.ma127.midterm.y2019_spring.p1_3
