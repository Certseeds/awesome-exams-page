module

public import awesome_exams.ma203a.final.y2022_fall_b.p4.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p4

@[expose] public section

open Filter Topology

/-- 第 4 题命题：反常积分 $\int_0^1 \frac{\sqrt{\arcsin x}}{\arctan x}\,dx$ 收敛，
即当 $\varepsilon \to 0^+$ 时，部分积分 $\int_\varepsilon^1 g(x)\,dx$ 的极限存在。 -/
abbrev p4_stmt : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun ε : ℝ => ∫ x in ε..(1:ℝ), g x)
    (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds L)

end

end awesome_exams.ma203a.final.y2022_fall_b.p4
