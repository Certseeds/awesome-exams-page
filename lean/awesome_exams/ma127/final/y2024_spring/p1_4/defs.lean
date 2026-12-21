module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_4

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-4 的给定对象

题面考察函数 $f(x)=x\sin x\cos x$ 在 $0$ 处的 $100$ 阶导数。
`iteratedDeriv 100 f14 0` 表示 $f^{(100)}(0)$。
-/

/-- 题设函数 $f(x)=x\sin x\cos x$。 -/
noncomputable def f14 (x : ℝ) : ℝ :=
  x * Real.sin x * Real.cos x

end

end awesome_exams.ma127.final.y2024_spring.p1_4
