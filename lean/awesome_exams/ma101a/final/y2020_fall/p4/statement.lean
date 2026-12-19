module

public import awesome_exams.ma101a.final.y2020_fall.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p4

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 4 题（计算题 4-1、4-2）

- 4-1：求 $\frac{dy}{dx}$，$y=(\sin x)^{\tan x}$，$0<x<\frac{\pi}{2}$；
  答案为 $y\bigl(\frac{\ln(\sin x)}{\cos^2 x}+1\bigr)$。
- 4-2：求 $\frac{d^2y}{dx^2}$，$y=x\int_0^x\sin(t^2)\,dt$；
  答案为 $2\sin(x^2)+2x^2\cos(x^2)$。

形式化约定：
- 4-1 命题只在 $0<x<\pi/2$ 上陈述，并使用 `HasDerivAt y4_1 ... x`；
- 4-2 命题对一切 $x\in\mathbb{R}$ 陈述，使用 `HasDerivAt (deriv y4_2) ... x`
  表示 $y''$ 在 $x$ 处存在且等于给定函数值。
-/

/-- 4-1：对 $0<x<\pi/2$，
$$\frac{d}{dx}(\sin x)^{\tan x}
= (\sin x)^{\tan x}\left(\frac{\ln(\sin x)}{\cos^2 x}+1\right).$$ -/
abbrev p4_1_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
    HasDerivAt y4_1
      (y4_1 x * (Real.log (Real.sin x) / Real.cos x ^ 2 + 1)) x

/-- 4-2：设 $y=x\int_0^x\sin(t^2)\,dt$，则对一切实数 $x$，
$$y''(x)=2\sin(x^2)+2x^2\cos(x^2).$$ -/
abbrev p4_2_stmt : Prop :=
  ∀ x : ℝ,
    HasDerivAt (deriv y4_2) (2 * Real.sin (x ^ 2) + 2 * x ^ 2 * Real.cos (x ^ 2)) x

/-- 第 4 题：两个小题结论的合取。 -/
abbrev p4_stmt : Prop := p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma101a.final.y2020_fall.p4
