module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p4

@[expose] public section

/-!
# 2024 秋 MA117 期中 第四大题

题面：设 `d/dx f(sin x)|_{x=0} = d/dx f^2(sin x)|_{x=0}`，且 `f'(0) ≠ 0`，
求 `f(0)`。

答案：`f(0) = 1/2`。

建模要点：把 `f^2(sin x)` 理解为 `(f(sin x))^2`。
由链式法则：
`(f(sin x))'|_{x=0} = f'(sin 0) * cos 0 = f'(0)`，
`((f(sin x))^2)'|_{x=0} = 2 f(0) f'(0)`。
等式给出 `f'(0) = 2 f(0) f'(0)`，结合 `f'(0) ≠ 0` 得 `f(0) = 1/2`。
命题只假设 `f` 在 `0` 可导（链式法则所需的全部条件），
两侧导数值用 `deriv` 表达。
-/

/-- 第四大题：由两导数相等且 `f'(0) ≠ 0` 推出 `f(0) = 1/2`。 -/
abbrev p4_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    DifferentiableAt ℝ f 0 →
    deriv (fun x : ℝ => f (Real.sin x)) 0 =
      deriv (fun x : ℝ => (f (Real.sin x)) ^ 2) 0 →
    deriv f 0 ≠ 0 →
    f 0 = 1 / 2

end

end awesome_exams.ma117.midterm.y2024_fall.p4
