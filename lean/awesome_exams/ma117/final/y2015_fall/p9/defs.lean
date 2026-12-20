module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p9

@[expose] public section

/-- 第 9 题（附加题）的题设函数类：在闭区间 $[0,2]$ 上二阶可导（端点处为单侧导数，
不要求 $f''$ 连续，也不要求 $[0,2]$ 外的可微性），且在 $[0,2]$ 上满足 $|f(x)|\le1$
与 $|f''(x)|\le1$。 -/
def IsAdmissible9 (f : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ f (Set.Icc (0 : ℝ) 2) ∧
    DifferentiableOn ℝ (derivWithin f (Set.Icc (0 : ℝ) 2)) (Set.Icc (0 : ℝ) 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 2, |f x| ≤ 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 2,
      |derivWithin (derivWithin f (Set.Icc (0 : ℝ) 2)) (Set.Icc (0 : ℝ) 2) x| ≤ 1)

end

end awesome_exams.ma117.final.y2015_fall.p9
