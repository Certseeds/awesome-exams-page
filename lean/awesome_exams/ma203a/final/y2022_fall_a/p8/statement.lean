module

public import awesome_exams.ma203a.final.y2022_fall_a.p8.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p8

@[expose] public section

/-- 第八题命题：反常积分 $\displaystyle\int_0^{+\infty} e^{-x}\frac{1-\cos x}{x}\,dx$
收敛且其值为 $\dfrac{1}{2}\ln 2$。
表示为：有限区间积分 `∫ x in (0:ℝ)..R, g x` 当 `R → +∞` 时趋于 `Real.log 2 / 2`。 -/
abbrev p8_stmt : Prop :=
  Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, g x) Filter.atTop (nhds (Real.log 2 / 2))

end

end awesome_exams.ma203a.final.y2022_fall_a.p8
