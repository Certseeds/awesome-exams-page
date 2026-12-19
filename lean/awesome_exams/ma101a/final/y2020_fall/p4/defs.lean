module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p4

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 4 题（计算题）的给定函数

- 4-1：$y=(\sin x)^{\tan x}$，$0<x<\frac{\pi}{2}$；
- 4-2：$y=x\int_0^x \sin(t^2)\,dt$。

编码约定：
- 三角函数取 `Real.sin`、`Real.tan`、`Real.cos`，自然对数取 `Real.log`；
- 4-1 中可变实数指数幂用 `Real.rpow`；
- 4-2 中的定积分用 `intervalIntegral` 的 `∫ t in (0:ℝ)..x, ...`。
-/

/-- 4-1 中的函数 $y=(\sin x)^{\tan x}$。 -/
noncomputable def y4_1 (x : ℝ) : ℝ := Real.sin x ^ Real.tan x

/-- 4-2 中的函数 $y=x\int_0^x \sin(t^2)\,dt$。 -/
noncomputable def y4_2 (x : ℝ) : ℝ := x * ∫ t in (0 : ℝ)..x, Real.sin (t ^ 2)

end

end awesome_exams.ma101a.final.y2020_fall.p4
