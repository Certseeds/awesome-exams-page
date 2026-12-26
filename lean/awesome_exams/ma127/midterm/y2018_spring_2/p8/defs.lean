module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p8

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第八题的给定对象

题面数列由
$$x_1=1,\qquad x_{n+1}=\frac{x_n}{2}+\frac{1}{x_n}$$
给出。用 `seq8 0` 对应 $x_1$，`seq8 n` 对应 $x_{n+1}$。
-/

/-- 第 8 题递推数列：$x_1=1$，$x_{n+1}=\frac{x_n}{2}+\frac{1}{x_n}$。 -/
noncomputable def seq8 : ℕ → ℝ
  | 0 => 1
  | n + 1 => seq8 n / 2 + 1 / seq8 n

end

end awesome_exams.ma127.midterm.y2018_spring_2.p8
