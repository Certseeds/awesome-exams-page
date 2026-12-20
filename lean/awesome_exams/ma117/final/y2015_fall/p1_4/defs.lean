module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_4

@[expose] public section

/-- 曲线 $y=x\ln x$（$x>0$）。 -/
noncomputable def curve14 (x : ℝ) : ℝ :=
  x * Real.log x

/-- 曲线 $y=x\ln x$ 在 `x₀` 处的切线（表示为 $y$ 关于 $x$ 的函数）。 -/
noncomputable def tangentLine14 (x₀ : ℝ) : ℝ → ℝ :=
  fun x => curve14 x₀ + deriv curve14 x₀ * (x - x₀)

end

end awesome_exams.ma117.final.y2015_fall.p1_4
