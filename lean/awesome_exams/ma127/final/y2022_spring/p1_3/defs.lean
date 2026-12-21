module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_3

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-3 的给定对象

题面讨论：若 $f(x,y)$ 在 $(x_0,y_0)$ 处有偏导数，则哪一个结论成立。
这里给出“偏导数存在”的切片可导表述。
-/

/-- 偏导数 $f_x(p)$ 存在。 -/
def partialDerivExistsX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$ 存在。 -/
def partialDerivExistsY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun y : ℝ => f (p.1, y)) p.2

end

end awesome_exams.ma127.final.y2022_spring.p1_3
