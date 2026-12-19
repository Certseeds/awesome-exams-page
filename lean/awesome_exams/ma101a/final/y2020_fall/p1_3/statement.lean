module
public import awesome_exams.ma101a.final.y2020_fall.p1_3.defs


set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2020_fall.p1_3

@[expose] public section

/-!
# MA101a 2020 秋 期末 第 1-3 题（判断题）

原题面：“在 $[a,b]$ 有界的函数在 $[a,b]$ 可积” 是一个**假**命题。
这里形式化其否定：存在 $[a,b]$ 上有界但不可积的函数。
反例取 $[0,1]$ 上的 Dirichlet 函数 `dirichlet`；上述 `defs.lean` 中
`RiemannIntegrableOn` 使用 Lebesgue 判别法（有界且几乎处处连续）作为
Riemann 可积性的等价刻画。详见 `defs.lean` 的说明。
-/

/-- 第 1-3 题（判断题，结论为假）：原断言（“有界必可积”）不成立。 -/
abbrev p1_3_stmt : Prop :=
  ¬ ∀ (a b : ℝ) (f : ℝ → ℝ),
      BoundedOnInterval f (Set.Icc a b) → RiemannIntegrableOn f a b

end

end awesome_exams.ma101a.final.y2020_fall.p1_3
