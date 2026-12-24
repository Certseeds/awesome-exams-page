module

public import awesome_exams.ma101a.final.y2020_fall.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-3 题（判断题）

原题面：“在 $[a,b]$ 有界的函数在 $[a,b]$ 可积” 是一个**假**命题。
这里形式化其否定：存在 $[a,b]$ 上有界但不可积的函数；其中 `RiemannIntegrableOn`
在 `defs.lean` 中按经典 Darboux 振幅和直接定义。
-/

/-- 第 1-3 题（判断题，结论为假）：原断言（“有界必可积”）不成立。 -/
abbrev p1_3_stmt : Prop :=
  ¬ ∀ (a b : ℝ) (f : ℝ → ℝ),
      BoundedOnInterval f (Set.Icc a b) → RiemannIntegrableOn f a b

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
