module

public import awesome_exams.ma203a.final.y2022_fall_a.p6.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p6

@[expose] public section

/-- 第六题命题：反常积分 $\displaystyle\int_0^{+\infty} \frac{\arctan x \cdot \sin^3 x}{x+1}\,dx$ 收敛。
表示为：存在有限实数极限 $L$，使得 `R → +∞` 时有限区间积分 `∫ x in 0..R, g x` 趋向 `nhds L`。
注意该积分仅为条件收敛（非绝对可积），因此不使用 `MeasureTheory.IntegrableOn g (Set.Ioi 0)` 建模；
`g` 在 `[0, +∞)` 上连续，各有限区间可积性由 `Continuous.intervalIntegrable` 保证。 -/
abbrev p6_stmt : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, g x) Filter.atTop (nhds L)

end

end awesome_exams.ma203a.final.y2022_fall_a.p6
